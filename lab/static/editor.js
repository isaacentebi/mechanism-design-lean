import {$,esc,icon,opt,pct,type,modelName} from './common.js'

const kinds = [['cost','Cost to do a job'],['value','Value of winning'],['forecast','Chance of success'],['table','Full market table']]
const rules = [['highest','Highest wins'],['lowest','Lowest wins'],['first','First always wins']]
const scores = [['linear','Probability of the realized outcome'],['confidence','Reported confidence alone'],['brier','Brier · 1 minus squared error']]
const book = [['shifted','Example 13 · shifted'],['base','Example 13 · base'],['flat','Example 13 · flat']]
const infos = [['seen','Visible'], ['hidden','Hidden'], ['signal','Clue']]
const names = {types:'types',kind:'report',payment:'payment',allocation:'assignment',tie:'ties',info:'visibility',count:'participants',entry:'entry fee',outside:'outside option'}
function payments(kind) {
  const who = kind==='cost'?'receives':'pays'
  const common = [['own',`Winner ${who} own report`], ['second',`Winner ${who} runner-up bid`],
    ['fixed',`Winner ${who} fixed amount`],['free','No payment'],['all',`Each participant ${who} own report`]]
  return kind==='value' ? [...common,['reward','Extra reward to winner'],...book] : common
}
function words(s,repaired) {
  const cost=s.kind==='cost'
  const noun=cost?'costs':s.kind==='forecast'?'beliefs':'values'
  const t = s.types.map((_,i)=>type(s,i)).join(', ')
  let recipient = s.allocation==='first'?s.names[0]+' always wins':cost&&s.allocation==='lowest'?'Lowest quote wins':rules.find(x=>x[0]===s.allocation)?.[1]
  if (s.allocation==='challenge') recipient = 'Highest eligible bid wins'
  if (s.allocation!=='first') recipient += s.tie==='fair'?' · fair draw on ties':s.tie==='holder'?' · holder first, then name order':' · ties favor earlier names'
  const payment = s.kind==='table'?'Custom charges for every profile':s.kind==='forecast'?scores.find(x=>x[0]===s.payment)[1]:
    payments(s.kind).find(x=>x[0]===s.payment)?.[1] + (s.amount?' of '+s.amount:'')
  const rows = [
    ['Players', s.count===1?s.names[0]:s.count+' agents · '+s.names.join(', ')],
    [s.kind==='table'?'Reports':'Private '+noun,t],
    [s.kind==='forecast'?'Scoring':'Award', s.kind==='table'?'As listed in the table':s.kind==='forecast'?payment:recipient]
  ]
  if (s.kind!=='forecast'||repaired) rows.push(['Payment',repaired?'Recalculated by Lean for each profile':payment])
  rows.push(['Entry & exit', (repaired?'Entry included':s.entry==='0'?'Free entry':'Entry costs '+s.entry)+' · leaving pays '+s.outside])
  if (s.kind==='forecast') rows.push(['Event','The report cannot change the chance of success'])
  if (s.info!=='seen') {
    const uniform=s.prior.every(x=>x===s.prior[0])
    rows.push(['Rival odds',uniform?'Independent, equally likely':'Independent · '+s.prior.map((x,j)=>type(s,j)+' at '+pct(x)).join(' · ')])
  }
  return rows
}

export function showReading(reading, result, repaired) {
  const s=result?.spec
  const gap = reading.questions || []
  const notes=[...(reading.notes||[])]
  if (s && s.kind!=='table') {
    if (s.count>1 && s.info==='seen' && !reading.spec.info) notes.push('Visibility was unspecified. Checking every rival report.')
    if (s.count>1 && s.allocation!=='first' && !reading.spec.tie) notes.push(s.tie==='holder'?'Ties favor the holder, then the earliest name.':s.tie==='fair'?'Assumed a fair draw on ties.':'Ties favor earlier names.')
    if (s.info!=='seen' && !reading.spec.prior && s.prior.every(x=>x===s.prior[0])) notes.push('Assumed independent, equally likely rival types.')
  }
  const ai = reading.suggested?.length ? `<p class="note">Suggested by ${esc(modelName(reading.method))} · ${esc(reading.suggested.map(x=>names[x]||x).join(', '))}. Check these assumptions.</p>` : ''
  const questions = gap.length?`<div class="notice"><b>${result?'What this reading leaves open':'Still needed for a grade'}</b><ul>${gap.map(q=>`<li>${esc(q)}</li>`).join('')}</ul></div>`:''
  $('reading').innerHTML = ai + questions + (s?`<dl class="facts">${words(s,repaired).map(([k,v])=>`<div><dt>${esc(k)}</dt><dd>${esc(v)}</dd></div>`).join('')}</dl>`:'')+
    notes.map(n=>`<p class="note">${esc(n)}</p>`).join('')
  $('info').innerHTML = s&&s.count>1?graph(s)+`<div class="divider"></div>
    <div class="info-title">What can each agent see?</div>
    <div class="seg" role="group" aria-label="Rival information">${infos.map(([k,v])=>`<button type="button" data-info="${k}" aria-pressed="${s.info===k}">${v}</button>`).join('')}</div>
    ${s.info==='signal'?`<label class="accuracy">Clue accuracy <input id="accuracy" aria-label="Clue accuracy" value="${esc(pct(s.accuracy))}"><button type="button" class="outline" id="setAcc">Apply</button></label>`:''}
    <p class="note">${s.info==='seen'?'Check each possible set of rival reports, even one that never occurs under a prior.':s.info==='hidden'?'Assume rivals report truthfully. Compare expected payoffs before seeing their reports.':'The clue names the first other agent’s report. Each report has the same accuracy. Errors are uniform across other possibilities.'}</p>` : ''
}

function graph(s) {
  if (s.allocation!=='challenge')return ''
  const {holder:h,names,edges}=s
  const linked=(a,b)=>edges.some(([i,j])=>i===a&&j===b)
  const who=names.filter((_,i)=>h===i||linked(i,h)).map(esc)
  return `<div class="divider"></div><div class="between"><b>Who can challenge whom?</b></div>
    <label class="holder">Current holder<select id="holder">${opt(names.map((x,j)=>[j,x]),h)}</select></label>
    <div class="scroll"><table class="matrix"><thead><tr><th>Challenger ↓</th>${names.map((n,j)=>`<th class="${h===j?'col':''}">${esc(n)}</th>`).join('')}</tr></thead>
    <tbody>${names.map((n,i)=>`<tr><th>${esc(n)}</th>${names.map((name,j)=>{
      const active=linked(i,j)
      return `<td class="${j===h?'col':''}">${i===j?'—':`<button data-from="${i}" data-to="${j}" aria-label="${esc(n)} can challenge ${esc(name)}" aria-pressed="${active}">${active?icon('tick'):'+'}</button>`}</td>`
    }).join('')}</tr>`).join('')}</tbody></table></div>
    <p class="note">Each row can challenge the marked columns. The shaded column decides this round. The current candidates are <b>${who.join(', ')}</b>.${s.payment==='second'?' An uncontested holder pays zero before any fee.':''}</p>`
}

const select = (name,title,options,x,wide=false) => `<label class="${wide?'wide':''}">${title}<select name="${name}">${opt(options,x)}</select></label>`
const field = (name,title,x,attrs='') => `<label>${title}<input name="${name}" value="${esc(x)}" ${attrs}></label>`
export function showFields(s) {
  const kind=s.kind||'cost', fc=kind==='forecast', custom=kind==='table'
  const chooser=fc?scores:payments(kind)
  const pay=s.payment||chooser[0][0]
  const html=[select('kind','Private information',kinds,kind,true)]
  if (custom) {
    html.push(`<label class="wide">Market in checkIC format<textarea rows="9" name="table" required>${esc(s.table)}</textarea></label>`)
  } else {
    if (!fc) html.push(field('count','Participants',s.count||'', 'type="number" min="1" required'),
      select('allocation','Assignment',kind==='value'?[...rules,['challenge','Seat challenge']]:rules,s.allocation||(kind==='cost'?'lowest':'highest')))
    html.push(`<label class="wide">${fc?'Beliefs':'Types'} and possible reports<input name="types" value="${esc((s.types||[]).join(', '))}" placeholder="${fc?'20%, 60%, 80%':'1, 4, 5'}" required></label>`)
    if (!fc) html.push(`<label class="wide">Names in priority order, optional<input name="names" value="${esc((s.names||[]).join(', '))}" placeholder="A, B"></label>`)
    html.push(select('payment',fc?'Score':'Payment',chooser,pay,true))
    if (['reward','fixed'].includes(pay)) html.push(field('amount','Fixed amount',s.amount??'','required'))
    const ties=[['fair','Fair draw'],['first','First in order']]
    if(s.allocation==='challenge') {
      ties.unshift(['holder','Holder first'])
      html.push(`<input type="hidden" name="holder" value="${esc(s.holder??0)}"><input type="hidden" name="edges" value="${esc(JSON.stringify(s.edges??[]))}"><p class="note wide">Edit challenge rights in the matrix after checking the reading. With no rights, only the holder can win.</p>`)
    }
    if (!fc) html.push(select('tie','Ties',ties,s.tie))
    html.push(field('entry','Entry fee',s.entry??0,'required'))
  }
  html.push(field('outside','Leaving pays',s.outside??0,'required'))
  if (!fc) {
    html.push(select('info','Rival reports',infos,s.info||'seen'))
    if (s.info && s.info!=='seen') html.push(`<label class="wide">Type probabilities, blank for uniform<input name="prior" placeholder="1/3, 1/3, 1/3" value="${esc((s.prior||[]).join(', '))}"></label>`)
    if (s.info==='signal') html.push(field('accuracy','Clue accuracy',s.accuracy??'75%','required'))
  }
  $('fields').innerHTML = html.join('') + `<button type="submit" class="primary wide">Check this reading ${icon('arrow')}</button>`
}

export function getFields() {
  const s=Object.fromEntries(new FormData($('fields')))
  for(const key of ['prior','types','names']) {
    if (s[key]) s[key]=s[key].split(key==='names'?/[,;]+/:/[\s,;]+/).map(x=>x.trim()).filter(Boolean)
    else delete s[key]
  }
  if (s.kind==='forecast') Object.assign(s,{count:1,allocation:'score'})
  if(s.allocation==='challenge') {
    s.holder=Number(s.holder??0)
    s.edges=s.edges?JSON.parse(s.edges):[]
  }
  return s
}
