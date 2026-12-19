import {$,esc,icon,api,ref,positive} from './common.js'

const tests = s=>[['lie','Changing report'],['exit','Leaving'],['efficiency',s.kind==='forecast'?'Changing score column':'Reassigning']]
const gain = x=>x && positive(x.gain)?x.gain:'0'

export function comparison(last,g) {
  if(last.spec.kind!==g.spec.kind||last.bounds===g.bounds)return
  const rows=tests(g.spec).map(([k,name])=>[name,gain(last.bounds[k]),gain(g.bounds[k])])
  if(rows.every(([,x,y])=>x===y))return
  $('report').insertAdjacentHTML('beforeend',`<div class="change-summary">
    <div><b>Largest gain in points</b><span>Before</span><span>Now</span></div>
    ${rows.map(([name,x,y])=>`<div><span>${name}</span><span>${x}</span><b>${y}</b></div>`).join('')}
    </div>`)
}

function summary(g) {
  const b=g.bounds, s=g.spec
  const verdict={pass:'Still passes',fail:'Still fails',uncertain:'Uncertain'}
  return `<div class="bounds">
    ${tests(s).map(([k,title])=>{
      const x=b[k]
      return `<div><span>${title}</span>${x?`<b class="${x.verdict}">${verdict[x.verdict]}</b>
       <small>Largest gain from a different choice is between ${x.low} and ${x.high}.</small>`:'<b>No alternative</b>'}</div>`
    }).join('')}
    </div>
    <p class="note">Each expected value may be off by up to ${b.error} points per agent. Comparing two reports doubles this error. Leaving has a known payoff. Comparing two outcomes counts the error twice for each agent. These bounds can be conservative. ${ref('Vohra/Interpretation/Fit.lean','Why')}</p>`
}

export function estimates(g) {
  const set=g.bounds.error!=='0'
  $('estimates').innerHTML=`<details class="card uncertainty" ${set?'open':''}>
    <summary>What if my estimates are off? ${icon('down')}</summary>
    <p class="note">Set a possible error in each person’s expected value, in points. Keep the bills, exit payoff, possible actions and information fixed.</p>
    <form class="accuracy" id="boundForm"><label for="errorSize">Error ±</label><input id="errorSize" value="${set?g.bounds.error:''}" placeholder="e.g. 0.05" required>
    <button class="outline">Check</button></form>
    <div id="range" aria-live="polite">${set?summary(g):''}</div></details>`
  $('boundForm').onsubmit=async e=>{
    e.preventDefault()
    const form=e.target, error=$('errorSize').value
    const box=$('range'), button=form.querySelector('button')
    button.disabled=true
    box.innerHTML='<p class="working">Checking the margins…</p>'
    try {
      const current=await api('grade',{spec:g.spec,repaired:g.repaired,error})
      if(!form.isConnected||current.scenario!==g.scenario)return
      g.bounds=current.bounds
      box.innerHTML=summary(g)
    } catch(err) {
      box.innerHTML=`<p class="error">${esc(err.message)}</p>`
    } finally {button.disabled=false}
  }
}
