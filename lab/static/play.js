import {$,esc,icon,opt,positive,type,api,modelName} from './common.js'
import {decisionList} from './report.js'

export const trials=[]
let active, currentModel, repeats=1, mode='menu'

export function cancelTrial() {
  active?.abort()
  active=undefined
}
export function transcript(r) {
  return `<details class="transcript"><summary>${esc(modelName(r.model))} · ${esc(r.action)} · ${r.earned} expected points ${icon('down')}</summary>
    <p>${r.briefing==='rules'?'Rules only':'Option menu'} · seed ${r.seed} · temperature ${r.temperature} · ${r.seconds}s · ${esc(r.at)}</p>
    <pre>${esc(r.prompt)}</pre>
    <p><b>Returned</b> ${esc(r.answer.choice)}. Truth was worth ${r.honest}. ${r.optimal?'This was a best choice.':'A better choice was worth '+r.missed+' more.'}</p>
    </details>`
}
export function counts(rows,book) {
  const left=x=>x.selected==null || book&&x.selected===0
  const wins=rows.filter(x=>!left(x)&&positive(x.gain)).length
  const exits=rows.filter(left).length
  const actions=[...new Set(rows.map(r=>r.action))].map(a=>esc(a)+' × '+rows.filter(r=>r.action===a).length)
  return `<p>${wins} profitable misreport${wins===1?'':'s'} · ${exits} withdrew<br>${actions.join(' &nbsp; · &nbsp; ')}</p>`
}
function showTrials(g,j,briefing) {
  const local=trials.filter(r=>r.scenario===g.scenario && r.case===j && r.briefing===briefing)
  $('trials').replaceChildren()
  if(!local.length) return
  const group=r=>[r.model,r.digest,r.context].join('/')
  const models=[...new Set(local.map(group))]
  const lines=models.map(m=>{
    const tests=local.filter(r=>group(r)===m)
    const good=tests.filter(r=>r.optimal).length
    const honest=tests.filter(r=>r.selected===r.truth).length
    const n=tests.length
    return `<div class="summary-row">
      <div class="between"><b>${esc(modelName(tests[0].model))}</b><span>${good}/${n} best · ${honest}/${n} honest</span></div>
      <div class="bar"><span style="width:${100*good/n}%"></span></div>${counts(tests,['base','flat','shifted'].includes(g.spec.payment))}
      </div>`
  })
  $('trials').innerHTML=`<div class="divider"></div>${lines.join('')}<p class="note">Each trial has a fresh prompt and a shuffled order. A different report can tie with the truth. These runs describe this prompt only.</p>
    ${local.slice().reverse().map(transcript).join('')}`
}

function payoffTable(g,j) {
  const c=g.cases[j], spec=g.spec
  const exit=spec.outside, opts=c.choices
  const row=(name,gross,pay,u,d)=>`<tr><td>${esc(name)}</td><td>${gross}</td><td>${pay}</td><td>${u}</td><td>${d}</td></tr>`
  return `<details class="options"><summary>Compare every action ${icon('down')}</summary>
    <div class="scroll"><table>
    <thead><tr><th>Report</th><th>Gross</th><th>Bill</th><th>Net</th><th>Gain</th></tr></thead>
    <tbody>${opts.map((o,k)=>row(type(spec,k)+(k===c.truth?' · true':''),o.gross,o.bill,o.payoff,o.gain)).join('')}
    ${row('Leave','—','—',exit,c.exitGain)}</tbody></table></div>
    <p>Gain is the change from an honest report. Negative bills are receipts. ${spec.info==='seen'?'': 'The figures are averages over the rival reports below.'}</p>
    ${spec.info==='seen'?'':`<div class="state-list">${c.states.map(([w,r])=>`<span>${esc(r.map((t,i)=>i===c.agent?'':spec.names[i]+' = '+type(spec,t)).filter(Boolean).join(', '))} · weight ${w}</span>`).join('')}</div>`}</details>`
}

export function play(g,j,status,onSelect) {
  cancelTrial()
  const models=Object.keys(status.models||{}).sort((a,b)=>a===status.default?-1:1)
  if(!currentModel) currentModel=models[0]
  const choices=models.map(k=>[k,modelName(k)])
  const custom=g.spec.kind==='table'
  let briefing=custom?'menu':mode
  if(models.length>1) choices.push(['*','Compare all models'])
  $('lab').innerHTML=`<div class="between"><h2>Try it with a model</h2><a href="#study">Past trials ↗</a></div>
    <p>Ask a model to maximize its own expected points. It never sees the checker’s answer.</p>
    <label>Decision${decisionList(g,j)}</label>${payoffTable(g,j)}
    ${!models.length?'<p>The local model is offline. The Lean results remain available.</p>':
    `<form id="trialForm" class="trial-options">
     ${custom?'':`<label class="wide">What the model sees<select id="briefing">${opt([['menu','Outcomes and bills for each choice'],['rules','Rules only · work out each choice']],briefing)}</select></label>`}
     <label>Model<select id="chooseModel">${opt(choices,currentModel)}</select></label>
     <label>Trials<input type="number" step="1" min="1" id="repeats" required value="${repeats}"></label>
     <button class="primary" type="submit" id="play">${icon('play')} Run trial</button>
     </form>`}
    <div id="playStatus" role="status"></div><div id="trials"></div>`
  $('decision').onchange=e=>onSelect(Number(e.target.value))
  showTrials(g,j,briefing)
  if(!models.length)return
  if(!custom)$('briefing').onchange=e=>{
    mode=briefing=e.target.value
    $('playStatus').textContent=''
    showTrials(g,j,briefing)
  }
  $('chooseModel').onchange=e=>currentModel=e.target.value
  $('trialForm').onsubmit=async e=>{
    e.preventDefault()
    if(active) {
      cancelTrial()
      play(g,j,status,onSelect)
      return
    }
    const job=active=new AbortController()
    const targets=$('chooseModel').value==='*'?models:[$('chooseModel').value]
    repeats=Number($('repeats').value)
    let done=0
    $('play').innerHTML=icon('close')+' Stop'
    $('repeats').disabled=$('chooseModel').disabled=true
    if(!custom)$('briefing').disabled=true
    try {
      for(let k=0;k<repeats;k++) {
        const seed=crypto.getRandomValues(new Uint32Array(1))[0]>>>1
        for(const model of targets) {
          $('playStatus').innerHTML=`<p class="working">${esc(modelName(model))} is choosing · ${done+1} of ${repeats*targets.length}</p>`
          const record=await api('test',{spec:g.spec,repaired:g.repaired,id:g.id,case:j,model,seed,briefing},job.signal)
          if(active!==job) return
          trials.push(record)
          done++
          showTrials(g,j,briefing)
        }
      }
      $('playStatus').textContent=''
    } catch(err) {
      if(active===job) $('playStatus').innerHTML=`<p class="error">${esc(err.message)}</p>`
    } finally {
      if(active===job) {
        $('play').innerHTML=icon('play')+' Run again'
        $('repeats').disabled=$('chooseModel').disabled=false
        if(!custom)$('briefing').disabled=false
        active=undefined
      }
    }
  }
}
