import {$,esc,icon,opt,positive,type,point,ref} from './common.js'

const title = s => s.kind==='forecast'?'Forecast':s.kind==='cost'?'Quote':s.kind==='value'?'Bid':'Report'
const action = (s,j) => title(s)+' '+type(s,j)
const role = s => ({forecast:'believes',cost:'has a cost of',value:'values it at',table:'has type'})[s.kind]
const rivalInfo = (s,c) => {
  if(s.count===1) return 'No rival'
  if(s.info==='hidden') return 'Rivals hidden'
  if(s.info==='signal') return 'Clue says '+type(s,c.clue)
  return c.states[0][1].map((t,j)=>j===c.agent?'':s.names[j]+' reports '+type(s,t)).filter(Boolean).join(', ')
}
export function caseName(s,c) {
  const who = s.kind==='forecast'?'Belief':s.names[c.agent]+' '+role(s)
  return who+' '+type(s,c.truth)+(s.count===1?'':' · '+rivalInfo(s,c))
}
const profile = (s,r) => r.map((t,i)=>s.names[i]+' = '+type(s,t)).join(', ')

function checks(g,focus) {
  const labels=[['lie','Honesty',g.scope.lie==null],['exit','Participation',g.scope.exit==null],
    ['efficiency',g.spec.kind==='forecast'?'Best score':'Efficiency',!g.full.improvement]]
  return `<div class="checks" role="group" aria-label="Three checks">${labels.map(([key,label,yes])=>
    `<button type="button" class="metric ${yes?'good':'bad'}" data-focus="${key}" aria-pressed="${key===focus}">
    <span class="dot">${icon(yes?'tick':'alert',14)}</span><span>${label}<b>${yes?'Pass':'Fail'}</b></span></button>`).join('')}</div>`
}
const winText = (s,choice) => {
  if(choice.win==null) return s.kind==='forecast'?'Expected points':'Gross value'
  if(choice.win==='0') return s.kind==='cost'?'No job':'Loses'
  if(choice.win==='1') return s.kind==='cost'?'Gets the job':'Wins'
  return choice.win+' chance'
}
function breakout(s,c,j,label,accent) {
  const left=j==null
  const p=left?{payoff:s.outside}:c.choices[j]
  let info = left?'Outside payoff':winText(s,p)
  if (!left) {
    const bill = p.bill.startsWith('-') ? 'receives '+p.bill.slice(1):'pays '+p.bill
    info += ' · '+ (p.win==null?p.gross+(p.bill==='0'?'':' · '+bill):bill)
  }
  return `<div class="move ${accent?'accent':''}">
    <div class="move-top"><span>${label}</span><b>${left?'Leave':esc(action(s,j))}</b></div>
    <div class="move-amount">${esc(p.payoff)} <small>${p.payoff==='1'?'point':'points'}</small></div>
    <div class="info-text">${esc(info)}</div></div>`
}

function visibleCaveat(g, focus) {
  const s=g.spec
  if (s.info==='seen') return ''
  const f=g.full[focus]
  const line=f? `With ${esc(profile(s,f.profile))}, ${esc(s.names[f.agent])} can gain <b>${f.gain}</b> by ${focus==='lie'?'reporting '+esc(type(s,f.report)):'leaving'}.`:
    'The test passes even if all rival reports are visible.'
  return `<div class="callout neutral">${icon('grid')}<div><b>Against each rival report</b><p>${line}</p>${f?'<button class="inline" data-open-seen>See this decision →</button>':''}</div></div>`
}
export function initial(g,focus) {
  focus=focus??(g.scope.lie!=null?'lie':g.scope.exit!=null?'exit':g.full.improvement?'efficiency':'lie')
  let j=g.scope[focus]
  const witness=focus==='efficiency'?g.full.improvement:g.full[focus]
  if(j==null && witness) {
    const i=witness.agent??(['cost','value'].includes(g.spec.kind)&&witness.new<g.spec.count?witness.new:0)
    j=g.cases.findIndex(c=>c.agent===i && c.truth===witness.profile[i] &&
      (g.spec.info!=='seen'||c.states[0][1].every((t,k)=>t===witness.profile[k])))
  }
  return {focus,j:j!=null&&j>=0?j:0}
}
function outcome(g) {
  const s=g.spec, f=g.full.improvement
  const fc=s.kind==='forecast', cost=s.kind==='cost'
  const objective = fc?'expected score':cost?'the smallest total cost':'maximum total private value'
  if(!f) return `<h2 class="headline">${fc?'Truth maximizes the score.':cost?'The lowest-cost worker gets the job.':'No allocation beats this one.'}</h2>
    <p class="explain">At truthful reports, every profile achieves ${objective}. ${fc?'This does not test forecast calibration.':'The test compares feasible outcomes before transfers, allowing ties.'}</p>`
  const phrase=fc?'Expected score can improve.':cost?'The job can cost less.':'A better allocation exists.'
  const largest=g.bounds.largest
  const show=x=>esc(!cost||x==='0'?x:x.startsWith('-')?x.slice(1):'-'+x)
  return `<h2 class="headline">${phrase}</h2>
    <p class="explain">At ${esc(profile(s,f.profile))}, changing the ${fc?'report':'assignment'} improves ${fc?'the expected score':cost?'total cost':'the sum of values'} by <b>${point(f.gain)}</b>.</p>
    <div class="duo">${[f.old,f.new].map((k,j)=>`<div class="move ${j?'accent':''}"><div class="move-top"><span>${j?'Better':'Selected'}</span><b>${esc(g.outcomes[k])}</b></div>
      <div class="move-amount">${show(j?f.after:f.before)}</div><div class="info-text">${fc?'Expected score':cost?'Total cost':'Total value'}</div></div>`).join(icon('arrow',18))}</div>
    ${largest && largest.gain!==f.gain?`<p class="note">Lean found the example above first. The largest improvement is <b>${point(largest.gain)}</b> at ${esc(profile(s,largest.profile))} by choosing ${esc(g.outcomes[largest.new])}.</p>`:''}
    <p class="subtle">${fc?'This measures expected points. Actual forecast accuracy needs separate evidence.':s.allocation==='challenge'?'The winner is best among eligible candidates. A higher-value candidate is excluded by the current challenge rights.':'Changing charges alone cannot change who wins at truthful reports.'}</p>`
}

function recommendation(g,back) {
  const {spec:s, raw:r}=g
  let body='',buttons=[]
  if (back) buttons.push(['back','Original rules'])
  if (r.cycle) {
    const {agent,reports,cost,profile:profile_}=r.cycle
    const others=profile_.map((t,j)=>j===agent?'':s.names[j]+' reports '+type(s,t)).filter(Boolean).join(', ')
    body=`<b>No price can fix every report.</b><p>For ${esc(s.names[agent])}${others?' when '+esc(others):''}, the cycle <strong>${esc(reports.map(t=>type(s,t)).join(' → '))}</strong> costs ${cost}. These are separate possible lies. The best prices still leave a gain of ${r.limit} against some fixed rival reports.</p>`
    if(!g.repaired) buttons.push(['repair','Minimize the gain'])
  } else if (g.repaired) {
    body=`<b>Repriced and checked again.</b><p>The original outcomes stay fixed. These are the highest charges that keep truth and participation weakly optimal against every report. They can include subsidies.</p>`
  } else if (g.full.lie||g.full.exit) {
    if (s.kind==='forecast'&&s.payment!=='brier') {
      body=`<b>Reward accurate forecasts.</b><p>A Brier score rewards the true belief strictly if the event is independent of the report and the forecaster maximizes expected points.</p>`
      buttons.push(['brier','Try Brier scoring'])
    } else if((s.kind==='cost'&&s.allocation==='lowest'||s.kind==='value'&&s.allocation==='highest') &&
               s.payment==='own' && s.count>1) {
      body=`<b>Try the runner-up’s price.</b><p>Keep the same winner. ${s.kind==='cost'?'Pay them the second-lowest quote.':'Charge them the second-highest bid.'} Then check all three results again.</p>`
      buttons.push(['second','Try this change'])
    } else if (s.payment==='shifted'||s.payment==='flat') {
      body=`<b>Keep the same average bill.</b><p>Collect 1½ instead of ${s.payment==='shifted'?'1¾':'1¼'} on a winning bid of 2 against 1. Use the base bills for all other cases. The averages match under the book’s equal odds.</p>`
      buttons.push(['base','Try base bills'])
    } else {
      body=`<b>The allocation allows truthful prices.</b><p>Lean found charges for every profile that remove the gain from lying or leaving, allowing ties and subsidies.</p>`
    }
    if(g.changed) buttons.push(['repair','Use Lean prices'])
  }
  if (s.kind==='cost' && s.allocation!=='lowest') buttons.push(['lowest','Give work to the lowest quote'])
  if (s.allocation==='challenge' && g.full.improvement) buttons.push(['open-seat','Let everyone challenge this holder'])
  if (s.kind==='value' && !['highest','challenge'].includes(s.allocation)) buttons.push(['highest','Award to the highest bid'])
  if (!body && !buttons.length) return ''
  return `<div class="advice">${body}<div class="buttons">${buttons.map(([k,label])=>`<button type="button" class="${k==='back'?'text-btn':'outline'}" data-change="${k}">${k==='back'?icon('undo'):''}${label}${k==='back'?'':icon('arrow',14)}</button>`).join('')}</div></div>`
}
function decisionText(g,c,exit) {
  const {spec:s,scope:u}=g
  const i=c.agent, t=c.truth
  const who=s.count===1?'The forecaster':s.names[i]
  let before=`${who} ${role(s)} ${type(s,t)}`
  if(s.kind==='table' || s.count===1&&s.kind!=='forecast') before=`${s.names[i]} has type ${type(s,t)}`
  if(s.count>1) before += s.info==='seen'?' and '+rivalInfo(s,c):s.info==='signal'?', with a clue of '+type(s,c.clue):' before seeing rival reports'
  const gain=exit?c.exitGain:c.gain, profitable=positive(gain)
  let phrase=exit?'Taking part pays at least as much.':c.tied?'Honesty ties for best.':'Truth is the best report.'
  if (profitable) phrase = (exit?'Leaving':'Reporting '+type(s,c.best))+' gains '+point(gain)+'.'
  const local=exit?'Leaving pays no more in this case.':c.tied?'A different report earns the same payoff.':'No other listed report pays more here.'
  let line=profitable?(exit?'Leaving pays more than telling the truth.':
    (s.kind==='cost'&&c.choices[t].win==='1'&&c.choices[c.best].win==='1'?
      'The same worker keeps the job and receives more.':'Changing just this report raises the expected payoff.')):local
  if (!exit && c.exitBeatsBest) line+=' Leaving pays more than every listed report.'
  if (s.kind==='forecast') line+=' This assumes the forecast cannot affect the event.'
  let scope=exit? (u.exit==null?'No truthful participant would earn more by leaving.':'At least one participant is better off leaving than reporting honestly.'):
    u.lie==null?`All ${g.cases.length} decisions pass.${u.ties?' A different report ties for best in '+u.ties+'.':''}`:
    `A lie pays in ${u.failing} of ${g.cases.length} decisions. The largest gain is ${g.cases[u.lie].gain}.`
  if (s.info==='signal'&&!exit) scope+=` Before the clue, the largest gain from changing reports based on it is ${point(u.adaptive)}.`
  return `<h2 class="headline">${esc(phrase)}</h2>
    <p class="explain">${esc(before)}. ${esc(line)}</p>
    <div class="duo">${breakout(s,c,t,'Honest',false)}${exit||c.alternate!=null?icon('arrow',18)+breakout(s,c,exit?null:profitable?c.best:c.alternate,exit?'Outside option':profitable?'Best report':c.tied?'Also optimal':'Alternative',profitable):''}</div>
    <p class="note">${esc(scope)}</p>${visibleCaveat(g,exit?'exit':'lie')}`
}
export function decisionList(g,j) {
  return `<select id="decision" aria-label="Choose a decision">${opt(g.cases.map((c,k)=>[k,caseName(g.spec,c)]),j)}</select>`
}
export function showReport(g,focus,j,back,conditional) {
  const s=g.spec, c=g.cases[j]
  $('report').innerHTML=`<div class="between"><div class="eyebrow">${icon('shield',17)} ${conditional?'Conditional reading':'Lean checker'}</div>
    <span class="profile-count">${g.rows.length} profiles · ${g.cases.length} decisions</span></div>
    ${checks(g,focus)}
    ${focus==='efficiency'?outcome(g):decisionText(g,c,focus==='exit')}
    ${recommendation(g,back)}`
}

export function tableReport(g) {
  const s=g.spec
  const local=g.cases
  const heading=s.names.map(n=>`<th>${esc(n)} pays</th>`).join('')
  const outcome=s.kind==='forecast'?'Report':'Outcome'
  const why=s.kind==='forecast'?'The belief is private. The event is external and the report cannot affect its probability. This test grades expected points. It does not measure real-world forecast accuracy.':'Each participant maximizes their own expected private value minus the bill. A cost counts as negative value. The three tests concern one report per participant, holding rivals fixed. They do not cover coalitions, later rounds or an unstated team objective.'
  const pre=s.info==='seen'?'Every possible report by others is checked, including one with zero prior probability.':'For honesty and participation the rivals report truthfully and their types are independent draws from the displayed probabilities. Every declared own type is checked. Efficiency covers every profile, including ones with zero prior probability.'
  const link=s.allocation==='challenge'?ref('Vohra/Challenge/All.lean','Challenge rights'):s.kind==='forecast'?ref('Vohra/Forecast/Market.lean','Forecast payoffs'):ref('Vohra/Beliefs/All.lean','Expected payoffs')
  $('evidence').innerHTML=`<details class="fold"><summary>All ${local.length} decisions<span>${icon('down')}</span></summary>
    <p>Choose any row to test it. Gains compare a single changed report with truth. Participation compares truth with leaving.</p>
    <div class="scroll"><table><thead><tr><th>Situation</th><th>Best report</th><th>Gain</th><th>Gain by leaving</th></tr></thead><tbody>
    ${local.map((c,k)=>`<tr><td><button class="inline" data-case="${k}">${esc(caseName(s,c))}</button></td><td>${esc(type(s,c.best))}${c.tied?' (tie)':''}</td><td class="${c.gain!=='0'?'hot':''}">${c.gain}</td><td>${c.exitGain}</td></tr>`).join('')}</tbody></table></div></details>
    <details class="fold"><summary>Outcomes &amp; bills<span>${icon('down')}</span></summary>
    <p>A negative bill is a payment to the agent. Amounts average over the tie lottery. Each row gives the original reports.</p>
    <div class="scroll"><table><thead><tr><th>Profile</th><th>${outcome}</th>${heading}</tr></thead><tbody>
    ${g.rows.map(r=>`<tr><td>${esc(profile(s,r.profile))}</td><td>${esc(g.outcomes[r.outcome])}</td>${r.bills.map(x=>`<td>${esc(x)}</td>`).join('')}</tr>`).join('')}</tbody></table></div>
    <button class="text-btn" data-save="table">${icon('download')} Checker input</button></details>
    <details class="fold"><summary>What the proof covers<span>${icon('down')}</span></summary><p>${why} ${pre}</p>
    <p>The formulas assume that a point is worth the same at every payoff. Participation uses the outside payoff of ${s.outside} at the time of the choice. The table subtracts that constant from values so Lean can compare to zero.</p>
    <p>Lean checks the exact rational table. Reading English, assigning values, and predicting what a model will do are separate tasks. Review the interpretation before relying on a result.</p>
    <p>${ref('Vohra/Regret/Report.lean','The three checks')} · ${link} · ${ref('evidence/axioms.txt','Axiom audit')}</p>
    <div class="buttons"><button class="text-btn" data-save="beliefs">${icon('download')} Decision weights</button><button class="text-btn" data-save="raw">${icon('download')} Lean output</button></div></details>`
}
