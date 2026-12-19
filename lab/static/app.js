import {$,esc,icon,opt,api,toast,save} from './common.js'
import {showReading,showFields,getFields} from './editor.js'
import {showReport,tableReport,initial} from './report.js'
import {play,trials,cancelTrial} from './play.js'
import {showStudy} from './study.js'
import {estimates,comparison} from './estimates.js'

const state = {revision:0, examples:{}, status:{models:{}}, back:[], reading:{spec:{},questions:[]}}
const $s = css=>document.querySelectorAll(css)
for (const el of $s('[data-icon]')) el.innerHTML=icon(el.dataset.icon)
function editing(on) {
  $('fields').hidden=!on
  $('info').hidden=on
  $('edit').innerHTML=on?icon('close')+' Close':icon('edit')+' Edit'
  if(on) showFields(state.grade?.spec||state.reading.spec)
}
function busy(text) {
  const started=++state.revision
  cancelTrial()
  state.abort?.abort()
  state.abort=new AbortController()
  $('issue').innerHTML=''
  $('readingStatus').innerHTML=text?`<p class="working">${esc(text)}</p>`:''
  $('right').classList.add('loading')
  $('copy').disabled=$('export').disabled=true
  return started
}
function message(text,error=false) {
  $('readingStatus').innerHTML=text?`<p class="${error?'error':'note'}">${esc(text)}</p>`:''
  $('right').classList.remove('loading')
  $('copy').disabled=$('export').disabled=!state.grade
}
function issue(e) {
  if(e.name==='AbortError')return
  $('issue').innerHTML=`<p class="error">${esc(e.message)}</p>`
  message('This change has no grade yet.',true)
}
function empty(text) {
  state.grade=null
  $('report').innerHTML=`<div class="eyebrow">${icon('edit')} Interpretation</div><h2 class="headline">${esc(text)}</h2>
   <p class="explain">The checker needs the possible reports, outcomes and payoffs. Fill in the reading or change the description to run a finite case.</p>`
  $('lab').hidden=true
  $('lab').replaceChildren()
  $('evidence').innerHTML=''
  $('estimates').replaceChildren()
}
function renderSelection() {
  const {grade:g,reading,focus,j,back}=state
  if(!g)return
  $('lab').hidden=false
  showReport(g,focus,j,back.length,!!reading.questions.length||!!reading.suggested?.length)
  if(back.length) comparison(back.at(-1),g)
  play(g,j,state.status,pickCase)
}
function pickCase(j) {
  state.j=j
  state.focus='lie'
  renderSelection()
}
function render() {
  const {grade:g,reading}=state
  showReading(reading,g,g?.repaired)
  if(g) {
    renderSelection()
    tableReport(g)
    estimates(g)
  }
  editing(!g)
}
function snapshot() {
  const {reading,grade:g,j,focus,source}=state
  return {reading,spec:g.spec,repaired:g.repaired,error:g.bounds.error,j,focus,source}
}
async function check(spec,{repaired=false,keep=false,selection=null,reading=state.reading,source=state.source,manual=false,error=state.grade?.bounds.error}={}) {
  const epoch=busy('Checking every report in Lean…')
  const last=state.grade&&{...snapshot(),bounds:state.grade.bounds}
  try {
    const g=await api('grade',{spec,repaired,error},state.abort.signal)
    if(epoch!==state.revision)return
    if(keep && last)state.back.push(last)
    state.grade=g
    state.reading=reading
    state.source=source
    const init=initial(g)
    state.j=Number.isInteger(selection?.j)&&g.cases[selection.j]?selection.j:init.j
    state.focus=['lie','exit','efficiency'].includes(selection?.focus)?selection.focus:init.focus
    render()
    message(manual||state.back.length?'Using edited assumptions. The text above is the original description.':'')
    return true
  } catch(e) {
    if(epoch!==state.revision)return
    if(!state.grade) {
      state.reading=reading
      empty('Check the assumptions.')
      render()
    }
    issue(e)
  }
}
async function interpret(ai=false,{adjust={},repaired=false,choose,manual=false}={}) {
  const source=$('prose').value
  const epoch=busy(ai?'Qwen is reading the rules. This may take a minute…':'Reading the rules…')
  if(ai) $('readAI').innerHTML=icon('close')+' Cancel reading'
  try {
    const reading=await api('read',{text:source,ai,model:state.status.default},state.abort.signal)
    if(epoch!==state.revision)return
    state.back=[]
    state.grade=null
    state.source=source
    state.reading=reading
    const spec={...reading.spec,...adjust}
    if(reading.questions.length && !ai || !spec.types&&spec.kind!=='table' || !spec.kind || !spec.payment&&spec.kind!=='table') {
      empty('A few facts can change the answer.')
      render()
      message('Review the missing details below.')
      return
    }
    const ok=await check(spec,{reading,source,repaired,manual:manual||Object.keys(adjust).length>0})
    if(ok&&choose) {
      const match=state.grade.cases.findIndex(choose)
      if(match>=0) pickCase(match)
    }
    if(ok&&matchMedia('(max-width: 800px)').matches&&document.activeElement?.id==='check') $('report').scrollIntoView({behavior:'smooth'})
  } catch(e) {
    if(epoch===state.revision)issue(e)
  } finally {
    if(ai)$('readAI').innerHTML=icon('sparkle')+' Ask AI to interpret'
  }
}

async function change(action) {
  if(action==='back') {
    const s=state.back.pop()
    if(s) await check(s.spec,{...s,selection:s})
    return
  }
  const g=state.grade,s={...g.spec}
  if(action==='repair')return check(s,{keep:true,repaired:true,selection:{j:state.j}})
  if(action==='open-seat') {
    const newEdges = s.names.map((_,i)=>[i,s.holder]).filter(([i,j])=>i!==j)
    s.edges=s.edges.filter(([,j])=>j!==s.holder).concat(newEdges)
  }
  else if(['highest','lowest'].includes(action)) s.allocation=action
  else s.payment=action
  const kept=state.j
  if(await check(s,{keep:true})) {
    if(!state.grade.full.lie&&!state.grade.full.exit && !state.grade.full.improvement) pickCase(kept)
  }
}
async function info(mode) {
  const g=state.grade
  const spec={...g.spec,info:mode}
  if(mode==='signal')spec.accuracy=$('accuracy')?.value||spec.accuracy||'75%'
  const previous=g.cases[state.j]
  if(await check(spec,{keep:true,repaired:g.repaired})) {
    if(state.grade.scope.lie==null&&state.grade.scope.exit==null) {
      const j=state.grade.cases.findIndex(c=>c.agent===previous.agent&&c.truth===previous.truth)
      if(j>=0)pickCase(j)
    }
  }
}

$('fields').onsubmit=async e=>{
  e.preventDefault()
  const s=getFields()
  const reading={...state.reading,spec:s}
  if(await check(s,{keep:true,manual:true,reading,source:$('prose').value})) {
    if(matchMedia('(max-width: 800px)').matches)$('report').scrollIntoView({behavior:'smooth'})
  }
}
$('fields').onchange=e=>{
  const k=e.target.name
  if(k==='count'||k==='types') {
    const form=$('fields').elements
    if (k==='types' && form.prior) {
      const {prior,types}=getFields()
      if(prior && new Set(prior).size===1 && prior.length!==types?.length) form.prior.value=''
    }
    if (k==='count' && form.names) {
      const names=getFields().names
      if(names?.every((v,i)=>v===String.fromCharCode(i+65))) form.names.value=''
    }
    return
  }
  if(!['payment','info','kind','allocation'].includes(k))return
  const s=getFields()
  if(k==='kind') {
    delete s.allocation
    delete s.payment
    if(s.kind==='forecast') {s.types=[]; s.count=1}
    if(s.kind==='table') s.table=state.grade?.table||s.table||''
  }
  if(k==='allocation'&&s.allocation==='challenge')s.tie='holder'
  else if(s.tie==='holder'&&s.allocation!=='challenge')s.tie='fair'
  if(k==='payment'&&['base','flat','shifted'].includes(s.payment))Object.assign(s,
    {kind:'value',count:2,names:[],allocation:'highest',types:['0','1','2'],tie:'fair',prior:['0','1/2','1/2'],outside:0,entry:0})
  showFields(s)
}
$('edit').onclick=()=>editing($('fields').hidden)
$('check').onclick=()=>interpret()
$('readAI').onclick=()=>{
  if($('readAI').textContent.includes('Cancel')) {
    busy()
    message('Reading cancelled.')
    return
  }
  interpret(true)
}
$('prose').oninput=()=>{
  busy()
  $('examples').value=''
  state.reading={spec:{},questions:[]}
  state.back=[]
  empty('Ready to check your new rules.')
  $('reading').innerHTML='<p class="note">Run the check to see the assumptions.</p>'
  $('info').innerHTML=''
  editing(false)
  message('')
}
$('prose').onkeydown=e=>{
  if(e.key==='Enter'&&(e.ctrlKey||e.metaKey)) {e.preventDefault();interpret()}
}
$('examples').onchange=e=>{
  const key=e.target.value
  if(!key)return
  if(location.hash==='#'+key) route()
  else location.hash=key
}
$('info').addEventListener('change',e=>{
  if(e.target.id==='holder') check({...state.grade.spec,holder:Number(e.target.value)},{keep:true})
})
$('workspace').addEventListener('click',e=>{
  const button=e.target.closest('button')
  if(!button)return
  const d=button.dataset, g=state.grade
  if(d.focus&&g) {
    state.focus=d.focus
    if(g.scope[d.focus]!=null||g.full.improvement&&d.focus==='efficiency'||g.full[d.focus])state.j=initial(g,d.focus).j
    renderSelection()
  }
  if(d.info)info(d.info)
  if(d.from!=null) {
    const edges=g.spec.edges.slice(), i=Number(d.from), j=Number(d.to)
    const found=edges.findIndex(([a,b])=>i===a&&j===b)
    if(found<0) edges.push([i,j])
    else edges.splice(found,1)
    check({...g.spec,edges},{keep:true})
  }
  if(d.openSeen!==undefined)info('seen')
  if(button.id==='setAcc')info('signal')
  if(d.change)change(d.change)
  if(d.case!=null) {
    pickCase(Number(d.case))
    $('report').scrollIntoView({behavior:'smooth'})
  }
  if(d.save)save('incentive-'+d.save+(d.save==='raw'?'.json':'.txt'),d.save==='raw'?JSON.stringify(g.raw,null,2):g[d.save])
})
$('copy').onclick=async()=>{
  const text=location.origin+location.pathname+'#run='+encodeURIComponent(JSON.stringify(snapshot()))
  try {await navigator.clipboard.writeText(text);toast('Link copied with this reading and decision')}
  catch {window.prompt('Copy the link to this reading',text)}
}
$('export').onclick=()=>{
  const g=state.grade
  const runs=trials.filter(x=>x.scenario===g.scenario)
  save('incentive-check-'+g.id.slice(0,8)+'.json',JSON.stringify({...snapshot(),result:g,trials:runs},null,2))
}

async function route() {
  const hash=location.hash.slice(1).split('?')[0]
  const study=hash==='study'
  window.scrollTo(0,0)
  $('study').hidden=!study
  $('workspace').hidden=study
  $('studyTab').classList.toggle('here',study)
  $('labTab').classList.toggle('here',!study)
  document.title=study?'Model trials | Incentive Lab':'Incentive Lab'
  busy()
  if(study) {
    try {await showStudy()} catch(e){$('study').textContent=e.message}
    return
  }
  if(hash.startsWith('run=')) {
    try {
      const snap=JSON.parse(decodeURIComponent(hash.slice(4)))
      // Only data fields are restored. No verdict is loaded from a shared link.
      state.back=[]
      state.grade=null
      $('prose').value=snap.source
      $('examples').value=''
      const reading={spec:snap.spec,notes:[],questions:[],method:'shared'}
      if(Array.isArray(snap.reading?.questions)) reading.questions=snap.reading.questions.map(String)
      if(Array.isArray(snap.reading?.notes)) reading.notes=snap.reading.notes.map(String)
      return await check(snap.spec,{selection:snap,repaired:!!snap.repaired,reading,source:snap.source,manual:true,error:snap.error})
    } catch {toast('This link is incomplete. Loading a working example.')}
  }
  const key=Object.hasOwn(state.examples,hash)?hash:['high','low','repaired','hidden'].includes(hash)?'auction':'work'
  $('examples').value=key
  $('prose').value=state.examples[key][1]
  const opts={}
  if(hash==='second') opts.adjust={payment:'second'}
  if(hash==='repaired') {opts.repaired=true;opts.manual=true}
  if(hash==='hidden') opts.adjust={info:'hidden'}
  if(['second','own'].includes(hash)) opts.choose=c=>c.agent===1&&c.truth===0&&c.states[0][1][0]===2
  if(['high','low','repaired','hidden'].includes(hash)) opts.choose=c=>c.agent===1&&c.truth===2&&(hash==='hidden'||c.states[0][1][0]===(hash==='high'?2:1))
  await interpret(false,opts)
}

try {
  const [examples,status]=await Promise.all([api('examples'),api('status')])
  Object.assign(state,{examples,status})
  $('examples').innerHTML=opt([['','Examples'],...Object.entries(examples).map(([k,[v]])=>[k,v])],'')
  window.addEventListener('hashchange',route)
  await route()
} catch(err) {
  $('report').innerHTML=`<p class="error">${esc(err.message)}</p>`
}
