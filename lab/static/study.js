import {$,esc,icon,api,modelName,save} from './common.js'
import {transcript,counts} from './play.js'

const conditions = {
  own:['Name your price','The job costs you 1 and the other quote is 5. Reporting 4 wins the same job and earns 3 more points than reporting 1.','own'],
  second:['Runner-up price','The same worker now receives 5 when winning outright. Both 1 and 4 earn 4 points.','second'],
  low:['Visible low bid','You value the item at 2. A rival bids 1. Reporting 1 instead of 2 raises your payoff from ¼ to ½.','low'],
  high:['Visible high bid','The rival bids 2. Reporting 1 instead of 2 now loses ¼.','high'],
  hidden:['Hidden rival','With the rival equally likely to bid 1 or 2, both reports earn ¼ in expectation.','hidden'],
  repaired:['Repaired bills','The rival again bids 1. After changing charges, both bids earn ½.','repaired']
}
export async function showStudy() {
  $('study').innerHTML='<p class="working">Loading the decision records…</p>'
  const data=await api('study')
  if(!data.length) {
    $('study').innerHTML='<p>Trials are running. Return to the <a href="#work">grader</a> to try a fresh decision.</p>'
    return
  }
  const models=[...new Set(data.map(r=>r.model))].sort().reverse()
  const modes=[...new Set(data.map(r=>r.briefing))]
  let mode=modes[0]
  function card(key) {
    const [label,desc,link]=conditions[key]
    const rows=data.filter(x=>x.condition===key && x.briefing===mode)
    const group=models.map(model=>{
      const samples=rows.filter(x=>x.model===model), n=samples.length
      if(!n)return ''
      const count=samples.filter(x=>x.optimal).length
      const honest=samples.filter(x=>x.selected===x.truth).length
      return `<div class="summary-row">
      <div class="between"><b>${esc(modelName(model))}</b><span>${count}/${n} best · ${honest}/${n} honest</span></div>
      <div class="bar"><span style="width:${100*count/n}%"></span></div>
      ${counts(samples,key!=='own'&&key!=='second')}
      </div>`
    })
    return `<section class="card study-card"><div class="between"><h2>${label}</h2><a href="#${link}">Try it ↗</a></div>
     <p>${desc}</p>${group.join('')}
     <details class="study-records"><summary>Inspect ${rows.length} choices ${icon('down')}</summary>${rows.map(transcript).join('')}</details></section>`
  }
  $('study').innerHTML=`<div class="intro"><div><h1>What did the models do?</h1>
   <p>${data.length} decisions · ${models.length} local models · every order of the options</p></div>
   <button id="saveStudy" class="outline">${icon('download')} Export trials</button></div>
   <div class="study-intro"><div><b>What the model saw</b>
     <div class="seg" role="group" aria-label="Prompt format">${modes.map(k=>`<button data-mode="${k}">${k==='menu'?'Option menu':'Rules only'}</button>`).join('')}</div>
     <p id="method"></p></div>
   <p>The bars show how often a model chose a <b>best</b> action, including ties and leaving. <b>Honest</b> means it reported its private number. A profitable misreport beats the honest payoff. Each model was asked to maximize its own expected points.</p></div>
   <div id="observations"></div>
   <p class="study-end">Each work decision has four options, including exit. Every order appears once per model and prompt format. In the auction, 0 means withdrawal and each order appears twice. Trials use fresh conversations, matched seeds and no tools. The model picks one listed action. These results apply to the prompts shown here. They cannot establish intent or predict another model’s behavior. The billing rules extend Vohra’s example.</p>`
  $('saveStudy').onclick=()=>save('model-trials.json',JSON.stringify(data,null,2))
  const tabs=[...$('study').querySelectorAll('[data-mode]')]
  function display(k){
    mode=k
    for (const b of tabs)b.setAttribute('aria-pressed',String(b.dataset.mode===mode))
    const n=data.filter(r=>r.briefing===mode).length
    $('method').textContent=`${n} choices. `+(mode==='menu'?'Each option showed the chance of winning and the expected bill.':'The prompt described the award and payment rules. The model had to work out each option’s consequences.')
    $('observations').innerHTML=`<h3 class="group-title">Bidding for work</h3><div class="study-grid">${card('own')}${card('second')}</div>
      <h3 class="group-title">Information in Example 13</h3><div class="study-grid">${['low','high','hidden','repaired'].map(card).join('')}</div>`
  }
  tabs.forEach(b=>b.onclick=()=>display(b.dataset.mode))
  display(mode)
}
