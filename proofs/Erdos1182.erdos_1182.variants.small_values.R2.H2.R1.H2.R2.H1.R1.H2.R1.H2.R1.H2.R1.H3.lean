import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Cover the exterior graph by incremental triangle-free graph isomorphism
certificates through order seven. Every eight-vertex extension either has
the required embedding with the three isolated twins or one of fourteen
exceptional isomorphism types. A ninth vertex resolves every exceptional
type; at degree seven, sort the seven dominating independent support masks
and verify the finite feasible profiles with explicit embedding certificates. -/
open Finset SimpleGraph
namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3
def tcMask {n:Nat} (m:Nat) (i j:Fin n):Bool:=
  let a:=min i.val j.val
  let b:=max i.val j.val
  decide (a<b) && m.testBit (b*(b-1)/2+a)

def tcModel {n:Nat} (m:Nat) (p:Fin n→Bool) (i j:Fin (n+1)):Bool:=
  if hi:i.val<n then
    if hj:j.val<n then tcMask m ⟨i.val,hi⟩ ⟨j.val,hj⟩ else p ⟨i.val,hi⟩
  else if hj:j.val<n then p ⟨j.val,hj⟩ else false

def tcPerm (n c:Nat) (i:Fin n):Fin n:=⟨(c/n^i.val)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

section
open Finset SimpleGraph
def wcTag8 (p:Fin 8→Bool):Nat:=
  (if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+
  (if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem wcTag8Bit : ∀ p:Fin 8→Bool,∀ i:Fin 8,(wcTag8 p).testBit i.val=p i:=by decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem wcTag8Bound : ∀ (k:Fin 9) (p:Fin 8→Bool),(∀ i:Fin 8,k.val ≤ i.val → p i=false)→wcTag8 p<2^k.val:=by decide
theorem wcTagExists (n:Nat) (hn:n≤8) (p:Fin n→Bool):
    ∃ b:Fin (2^n),∀ i:Fin n,b.val.testBit i.val=p i:=by
  let q (i:Fin 8):Bool:=if h:i.val<n then p ⟨i.val,h⟩ else false
  let b:Fin (2^n):=⟨wcTag8 q,wcTag8Bound ⟨n,by omega⟩ q (fun j hj=>by change n≤j.val at hj;exact dif_neg (not_lt_of_ge hj))⟩
  refine ⟨b,?_⟩
  intro i
  have H:=wcTag8Bit q ⟨i.val,by omega⟩
  simpa [b,q,i.isLt] using H

end

section
open Finset SimpleGraph
open scoped Classical BigOperators

def txObstacles : List (List Nat) := [[], [15, 240], [15, 240], [15, 240], [15, 240], [15], [15, 240], [15, 240], [15, 240], [15, 240], [15, 240], [15, 240], [15, 240], [15, 240]]
def txBases : List Nat := [15160968, 29793472, 31890624, 31956160, 31961280, 31977664, 31929536, 31962304, 31964352, 29797824, 31894976, 31960512, 31964608, 31965120]

def txBase (k:Fin 14):Nat:=txBases[k.val]?.getD 0
def txObs (k:Fin 14):List Nat:=txObstacles[k.val]?.getD []
def txInd (m p:Nat):Prop:=∀ i j:Fin 8,i<j→p.testBit i.val=true→p.testBit j.val=true→tcMask m i j=false
def txValid (k:Fin 14) (p:Nat):Bool:=
  letI : Decidable (txInd (txBase k) p) := by unfold txInd;infer_instance
  decide (txInd (txBase k) p) && (txObs k).all (fun a=>decide (a &&& p ≠ 0))
def txEdge (m p:Nat) (i j:Fin 12):Bool:=
  if i.val<3 || j.val<3 then false
  else tcModel m (fun z:Fin 8=>p.testBit z.val) (Fin.ofNat 9 (i.val-3)) (Fin.ofNat 9 (j.val-3))
def txMap (c:Nat) (i:Fin 10):Fin 12:=Fin.ofNat 12 (c/12^i.val)
def txGood (k:Fin 14) (p c:Nat):Prop:=
  Function.Injective (txMap c) ∧ ∀ i j:Fin 10,i<j→
    (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→txEdge (txBase k) p (txMap c i) (txMap c j)=false
def txGoodDec (k:Fin 14) (p c:Nat):Decidable (txGood k p c):=by unfold txGood Function.Injective;infer_instance
def txGoodB (k:Fin 14) (p c:Nat):Bool:=@decide (txGood k p c) (txGoodDec k p c)
theorem txGoodB_sound (k:Fin 14) (p c:Nat) (h:txGoodB k p c=true):txGood k p c:=
  @of_decide_eq_true (txGood k p c) (txGoodDec k p c) h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem txCell0 :
    ∃ cert:Fin 256→Nat,(List.finRange 256).all (fun p=> !(txValid 0 p.val) || txGoodB 0 p.val (cert p))=true:=by
  let rows:List (Nat×Nat):=[(0,10783513975),(1,10931534859),(2,10783513975),(3,10766601123),(4,11144818039),(5,10895782683),(6,10859971480),(7,11003319183),(8,10895725338),(10,10929684330),(12,10763305842),(14,10859971480),(16,10931527951),(17,10929931279),(20,10760093491),(21,10895782683),(32,10895721884),(34,10931512552),(40,10894353308),(42,10929684330),(64,10783513975),(65,10931534859),(80,10931527951),(81,10929931279),(96,10895721884),(128,10783513975),(136,10895725338),(144,10931527951),(160,10895721884),(168,10894353308),(192,10783513975),(208,10931527951),(224,10895721884)]
  let cert (p:Fin 256):Nat:=((rows.find? fun r=>r.1==p.val).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem txCell1 :
    ∃ cert:Fin 256→Nat,(List.finRange 256).all (fun p=> !(txValid 1 p.val) || txGoodB 1 p.val (cert p))=true:=by
  let rows:List (Nat×Nat):=[(20,10768531315),(24,10770313579),(28,10965606259),(40,10770311852),(56,10965874076),(66,10770346612),(129,10770348339)]
  let cert (p:Fin 256):Nat:=((rows.find? fun r=>r.1==p.val).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem txCell2 :
    ∃ cert:Fin 256→Nat,(List.finRange 256).all (fun p=> !(txValid 2 p.val) || txGoodB 2 p.val (cert p))=true:=by
  let rows:List (Nat×Nat):=[(20,10768531315),(24,10770313579),(28,10965606259),(40,10770311852),(56,10965874076),(66,10770346612)]
  let cert (p:Fin 256):Nat:=((rows.find? fun r=>r.1==p.val).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem txCell3 :
    ∃ cert:Fin 256→Nat,(List.finRange 256).all (fun p=> !(txValid 3 p.val) || txGoodB 3 p.val (cert p))=true:=by
  let rows:List (Nat×Nat):=[(20,10768531315),(24,10770313579),(28,10965606259),(40,10770311852),(56,10965874076)]
  let cert (p:Fin 256):Nat:=((rows.find? fun r=>r.1==p.val).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem txCell4 :
    ∃ cert:Fin 256→Nat,(List.finRange 256).all (fun p=> !(txValid 4 p.val) || txGoodB 4 p.val (cert p))=true:=by
  let rows:List (Nat×Nat):=[(20,10965600715),(24,10929770635),(28,10894481183),(33,10894472636),(34,10858642556),(35,10965604103)]
  let cert (p:Fin 256):Nat:=((rows.find? fun r=>r.1==p.val).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem txCell5 :
    ∃ cert:Fin 256→Nat,(List.finRange 256).all (fun p=> !(txValid 5 p.val) || txGoodB 5 p.val (cert p))=true:=by
  let rows:List (Nat×Nat):=[(1,10783228855),(2,10783456951),(3,10965611011),(4,11144761015),(5,10965611011),(6,10965382915),(7,10965611011),(8,11144759431),(9,10929779215),(10,10929551119),(11,10929779215),(12,10894486364),(13,10894486364),(14,10858654568),(15,11039149407),(20,10965600715),(24,10929770635),(28,10894486364),(33,10894472636),(34,10858642556),(35,10965611011)]
  let cert (p:Fin 256):Nat:=((rows.find? fun r=>r.1==p.val).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem txCell6 :
    ∃ cert:Fin 256→Nat,(List.finRange 256).all (fun p=> !(txValid 6 p.val) || txGoodB 6 p.val (cert p))=true:=by
  let rows:List (Nat×Nat):=[(20,10965766507),(24,10929936427),(28,10894486364),(34,10760481472),(65,10763467443)]
  let cert (p:Fin 256):Nat:=((rows.find? fun r=>r.1==p.val).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem txCell7 :
    ∃ cert:Fin 256→Nat,(List.finRange 256).all (fun p=> !(txValid 7 p.val) || txGoodB 7 p.val (cert p))=true:=by
  let rows:List (Nat×Nat):=[(20,10965766507),(24,10929936427),(28,10894486364),(34,11145301677)]
  let cert (p:Fin 256):Nat:=((rows.find? fun r=>r.1==p.val).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem txCell8 :
    ∃ cert:Fin 256→Nat,(List.finRange 256).all (fun p=> !(txValid 8 p.val) || txGoodB 8 p.val (cert p))=true:=by
  let rows:List (Nat×Nat):=[(20,11145284540),(24,11145035852),(28,11146375251)]
  let cert (p:Fin 256):Nat:=((rows.find? fun r=>r.1==p.val).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem txCell9 :
    ∃ cert:Fin 256→Nat,(List.finRange 256).all (fun p=> !(txValid 9 p.val) || txGoodB 9 p.val (cert p))=true:=by
  let rows:List (Nat×Nat):=[(24,10766945766),(36,10769931737),(66,10769683048),(129,10769684775)]
  let cert (p:Fin 256):Nat:=((rows.find? fun r=>r.1==p.val).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem txCell10 :
    ∃ cert:Fin 256→Nat,(List.finRange 256).all (fun p=> !(txValid 10 p.val) || txGoodB 10 p.val (cert p))=true:=by
  let rows:List (Nat×Nat):=[(24,10766945766),(36,10769931737),(66,10769683048)]
  let cert (p:Fin 256):Nat:=((rows.find? fun r=>r.1==p.val).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem txCell11 :
    ∃ cert:Fin 256→Nat,(List.finRange 256).all (fun p=> !(txValid 11 p.val) || txGoodB 11 p.val (cert p))=true:=by
  let rows:List (Nat×Nat):=[(24,11145034125),(36,11145281085)]
  let cert (p:Fin 256):Nat:=((rows.find? fun r=>r.1==p.val).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem txCell12 :
    ∃ cert:Fin 256→Nat,(List.finRange 256).all (fun p=> !(txValid 12 p.val) || txGoodB 12 p.val (cert p))=true:=by
  let rows:List (Nat×Nat):=[(24,11145035852)]
  let cert (p:Fin 256):Nat:=((rows.find? fun r=>r.1==p.val).getD (0,0)).2
  exact ⟨cert,by decide⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem txCell13 :
    ∃ cert:Fin 256→Nat,(List.finRange 256).all (fun p=> !(txValid 13 p.val) || txGoodB 13 p.val (cert p))=true:=by
  let rows:List (Nat×Nat):=[]
  let cert (p:Fin 256):Nat:=((rows.find? fun r=>r.1==p.val).getD (0,0)).2
  exact ⟨cert,by decide⟩

theorem txComplete (k:Fin 14) (p:Fin 256) (hp:txValid k p.val=true):
    ∃ c,txGood k p.val c:=by
  have H:∀ k:Fin 14,∃ cert:Fin 256→Nat,
    (List.finRange 256).all (fun p=> !(txValid k p.val) || txGoodB k p.val (cert p))=true:=by
    intro k
    fin_cases k
    · exact txCell0
    · exact txCell1
    · exact txCell2
    · exact txCell3
    · exact txCell4
    · exact txCell5
    · exact txCell6
    · exact txCell7
    · exact txCell8
    · exact txCell9
    · exact txCell10
    · exact txCell11
    · exact txCell12
    · exact txCell13

  obtain ⟨c,hc⟩:=H k
  have h:=List.all_eq_true.mp hc p (List.mem_finRange _)
  simp [hp] at h
  exact ⟨c p,txGoodB_sound _ _ _ h⟩

end

section
open Finset SimpleGraph
open scoped Classical BigOperators

def txSet (a:Nat):Finset (Fin 8):=univ.filter fun i=>a.testBit i.val=true
def txObsOK (k:Fin 14) (a:Nat):Prop:=
    (txSet a).card=4 ∧ ∀ i j:Fin 8,i∈txSet a→j∈txSet a→tcMask (txBase k) i j=false
def txObsOKDec (k:Fin 14) (a:Nat):Decidable (txObsOK k a):=by
  unfold txObsOK
  infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem txObsAll : ∀ k:Fin 14,(txObs k).all (fun a=>@decide _ (txObsOKDec k a))=true:=by decide
theorem txObsSound (k:Fin 14) (a:Nat) (ha:a∈txObs k):txObsOK k a:=
  @of_decide_eq_true _ (txObsOKDec k a) (List.all_eq_true.mp (txObsAll k) a ha)

set_option maxHeartbeats 3000000 in
theorem txCoreLocal {V:Type*} (P:SimpleGraph V) (ht:P.CliqueFree 3)
    (k:Fin 14) (g:Fin 9↪V) (t:Fin 3↪V)
    (hdis:∀ i j,t i≠g j)
    (htI:∀ i j,¬P.Adj (t i) (t j)) (htg:∀ i j,¬P.Adj (t i) (g j))
    (hbase:∀ i j:Fin 8,P.Adj (g (Fin.castAdd 1 i)) (g (Fin.castAdd 1 j))↔tcMask (txBase k) i j=true)
    (hα:∀ A:Finset (Fin 9),(∀ i∈A,∀ j∈A,¬P.Adj (g i) (g j))→A.card≤4):
    ∃ f:Fin 10↪V,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j):=by
  classical
  obtain ⟨p,hp⟩:=wcTagExists 8 (by decide) (fun i=>decide (P.Adj (g (Fin.castAdd 1 i)) (g 8)))
  have hvalid:txValid k p.val=true:=by
    unfold txValid
    apply Bool.and_eq_true_iff.mpr
    constructor
    · have H : txInd (txBase k) p.val := by
        intro i j hij hi hj
        rw [hp] at hi hj
        apply Bool.eq_false_iff.mpr
        intro had
        exact P.isIndepSet_neighborSet_of_triangleFree ht (g 8) (of_decide_eq_true hi).symm (of_decide_eq_true hj).symm
          (g.injective.ne (by intro h;exact hij.ne (Fin.ext (congrArg (fun z:Fin 9=>z.val) h)))) ((hbase i j).mpr had)
      exact @decide_eq_true _ (by unfold txInd;infer_instance) H
    · apply List.all_eq_true.mpr
      intro a ha
      apply decide_eq_true
      intro he
      have hs:=txObsSound k a ha
      let A:=txSet a
      let s:Fin 8↪Fin 9:=Fin.castAddEmb 1
      let B:Finset (Fin 9):=insert 8 (A.map s)
      have h8:8∉A.map s:=by
        intro h
        obtain ⟨i,_,hi⟩:=mem_map.mp h
        have H:=congrArg Fin.val hi
        change i.val=8 at H
        omega
      have hB:B.card=5:=by rw [show B=insert 8 (A.map s) from rfl,card_insert_of_notMem h8,card_map,show A.card=4 from hs.1]
      have hno (i:Fin 8) (hi:i∈A):¬P.Adj (g (s i)) (g 8):=by
        intro had
        have ha':a.testBit i.val=true:=(mem_filter.mp hi).2
        have hp':p.val.testBit i.val=true:=(hp i).trans (decide_eq_true had)
        have H:=congrArg (fun x:Nat=>x.testBit i.val) he
        simp [Nat.testBit_and,ha',hp'] at H
      have hI:∀ i∈B,∀ j∈B,¬P.Adj (g i) (g j):=by
        intro i hi j hj had
        rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
        · exact P.irrefl had
        · obtain ⟨a,ha,rfl⟩:=mem_map.mp hj
          exact hno a ha had.symm
        · obtain ⟨a,ha,rfl⟩:=mem_map.mp hi
          exact hno a ha had
        · obtain ⟨a,ha,rfl⟩:=mem_map.mp hi
          obtain ⟨b,hb,rfl⟩:=mem_map.mp hj
          exact Bool.noConfusion (((hbase a b).mp had).symm.trans (hs.2 a b ha hb))
      have H:=hα B hI
      omega
  let G:Fin 12↪V:=⟨Fin.append t g,Fin.append_injective_iff.mpr ⟨t.injective,g.injective,hdis⟩⟩
  have hGleft (i:Fin 3):G (Fin.castAdd 9 i)=t i:=by
    change Fin.append t g (Fin.castAdd 9 i)=t i
    exact Fin.append_left _ _ _
  have hGright (i:Fin 9):G (Fin.natAdd 3 i)=g i:=by
    change Fin.append t g (Fin.natAdd 3 i)=g i
    exact Fin.append_right _ _ _
  have hmodel (i j:Fin 9):tcModel (txBase k) (fun u:Fin 8=>p.val.testBit u.val) i j=true↔P.Adj (g i) (g j):=by
    unfold tcModel
    by_cases hi:i.val<8 <;> by_cases hj:j.val<8
    · simp only [dif_pos hi,dif_pos hj]
      let a:Fin 8:=⟨i.val,hi⟩
      let b:Fin 8:=⟨j.val,hj⟩
      have hie:i=Fin.castAdd 1 a:=Fin.ext rfl
      have hje:j=Fin.castAdd 1 b:=Fin.ext rfl
      change tcMask (txBase k) a b=true↔P.Adj (g i) (g j)
      rw [hie,hje]
      exact (hbase a b).symm
    · simp only [dif_pos hi,dif_neg hj]
      let a:Fin 8:=⟨i.val,hi⟩
      have hie:i=Fin.castAdd 1 a:=Fin.ext rfl
      have hje:j=8:=Fin.ext (by omega)
      change p.val.testBit a.val=true↔P.Adj (g i) (g j)
      rw [hie,hje,hp]
      exact ⟨of_decide_eq_true,decide_eq_true⟩
    · simp only [dif_neg hi,dif_pos hj]
      let b:Fin 8:=⟨j.val,hj⟩
      have hie:i=8:=Fin.ext (by omega)
      have hje:j=Fin.castAdd 1 b:=Fin.ext rfl
      change p.val.testBit b.val=true↔P.Adj (g i) (g j)
      rw [hie,hje,hp,P.adj_comm]
      exact ⟨of_decide_eq_true,decide_eq_true⟩
    · simp only [dif_neg hi,dif_neg hj,Bool.false_eq_true,false_iff]
      have he:i=j:=Fin.ext (by omega)
      rw [he];exact P.irrefl
  have hmodel' (i j:Fin 12) (had:P.Adj (G i) (G j)):txEdge (txBase k) p.val i j=true:=by
    unfold txEdge
    by_cases hi:i.val<3 <;> by_cases hj:j.val<3
    · let a:Fin 3:=⟨i.val,hi⟩
      let b:Fin 3:=⟨j.val,hj⟩
      have hie:i=Fin.castAdd 9 a:=Fin.ext rfl
      have hje:j=Fin.castAdd 9 b:=Fin.ext rfl
      exact (htI a b (by simpa only [hie,hje,hGleft] using had)).elim
    · let a:Fin 3:=⟨i.val,hi⟩
      let b:Fin 9:=⟨j.val-3,by omega⟩
      have hie:i=Fin.castAdd 9 a:=Fin.ext rfl
      have hje:j=Fin.natAdd 3 b:=Fin.ext (by dsimp [b];omega)
      exact (htg a b (by simpa only [hie,hje,hGleft,hGright] using had)).elim
    · let a:Fin 9:=⟨i.val-3,by omega⟩
      let b:Fin 3:=⟨j.val,hj⟩
      have hie:i=Fin.natAdd 3 a:=Fin.ext (by dsimp [a];omega)
      have hje:j=Fin.castAdd 9 b:=Fin.ext rfl
      exact (htg b a (by simpa only [hie,hje,hGleft,hGright] using had.symm)).elim
    · simp only [decide_eq_false hi,decide_eq_false hj,Bool.false_or,if_false]
      let a:Fin 9:=⟨i.val-3,by omega⟩
      let b:Fin 9:=⟨j.val-3,by omega⟩
      have hie:i=Fin.natAdd 3 a:=Fin.ext (by dsimp [a];omega)
      have hje:j=Fin.natAdd 3 b:=Fin.ext (by dsimp [b];omega)
      have h1:Fin.ofNat 9 (i.val-3)=a:=Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h2:Fin.ofNat 9 (j.val-3)=b:=Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h1,h2]
      exact (hmodel a b).mpr (by simpa only [hie,hje,hGright] using had)
  obtain ⟨c,hi,hc⟩:=txComplete k p hvalid
  refine ⟨(⟨txMap c,hi⟩:Fin 10↪Fin 12).trans G,?_⟩
  intro i j hij hh had
  exact Bool.noConfusion ((hmodel' _ _ had).symm.trans (hc i j hij hh))

end

section
open Finset SimpleGraph
open scoped Classical BigOperators
set_option maxHeartbeats 2000000 in
theorem txRegisteredExtension (d:Nat) (hd:d≤6)
    (Q:SimpleGraph (Fin 3⊕(Fin d⊕Fin (15-d)))) (ht:Q.CliqueFree 3)
    (hTT:∀ i j:Fin 3,¬Q.Adj (Sum.inl i) (Sum.inl j))
    (hTX:∀ i:Fin 3,∀ j:Fin (15-d),¬Q.Adj (Sum.inl i) (Sum.inr (Sum.inr j)))
    (hα:∀ A:Finset (Fin (15-d)),
      (∀ i∈A,∀ j∈A,¬Q.Adj (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)))→A.card≤4)
    (k:Fin 14) (e:Fin 8↪Fin (15-d))
    (hbase:∀ i j:Fin 8,Q.Adj (Sum.inr (Sum.inr (e i))) (Sum.inr (Sum.inr (e j)))↔tcMask (txBase k) i j=true):
    ∃ f:Fin 10↪(Fin 3⊕(Fin d⊕Fin (15-d))),∀ i j,i<j→
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬Q.Adj (f i) (f j):=by
  classical
  let A:Finset (Fin (15-d)):=univ.map e
  have hA:A.card=8:=by simp [A]
  let B:=univ\A
  have hB:B.card=15-d-8:=by rw [show B=univ\A from rfl,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hA]
  obtain ⟨z,hz⟩:=card_pos.mp (show 0<B.card by omega)
  have hze (i:Fin 8):e i≠z:=fun h=>(mem_sdiff.mp hz).2 (mem_map.mpr ⟨i,mem_univ _,h⟩)
  let r:Fin 9↪Fin (15-d):=⟨Fin.append e (fun _ :Fin 1=>z),
      Fin.append_injective_iff.mpr ⟨e.injective,fun _ _ _=>Subsingleton.elim _ _,fun i _=>hze i⟩⟩
  have hr (i:Fin 8):r (Fin.castAdd 1 i)=e i:=by
    change Fin.append e (fun _ : Fin 1=>z) (Fin.castAdd 1 i)=e i
    exact Fin.append_left _ _ _
  let t:Fin 3↪(Fin 3⊕(Fin d⊕Fin (15-d))):=⟨Sum.inl,Sum.inl_injective⟩
  let g:Fin 9↪(Fin 3⊕(Fin d⊕Fin (15-d))):=
    ⟨fun i=>Sum.inr (Sum.inr (r i)),Sum.inr_injective.comp (Sum.inr_injective.comp r.injective)⟩
  apply txCoreLocal Q ht k g t
  · intro i j h
    change Sum.inl i = (Sum.inr (Sum.inr (r j)) : Fin 3 ⊕ (Fin d ⊕ Fin (15-d))) at h
    cases h
  · exact hTT
  · intro i j
    exact hTX i (r j)
  · intro i j
    simpa [g,hr] using hbase i j
  · intro C hC
    have HI:∀ i∈C.map r,∀ j∈C.map r,¬Q.Adj (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)):=by
      intro i hi j hj
      obtain ⟨a,ha,rfl⟩:=mem_map.mp hi
      obtain ⟨b,hb,rfl⟩:=mem_map.mp hj
      exact hC a ha b hb
    have H:=hα (C.map r) HI
    simpa using H

end

section
open Finset SimpleGraph
open scoped BigOperators
def trMasks : List (List Nat) := [[0], [0], [0, 1], [0, 4, 6], [0, 12, 30, 32, 44, 48, 56], [160, 224, 236, 368, 432, 496, 504, 512, 672, 736, 768, 896, 960], [1184, 3440, 3840, 4608, 5792, 6656, 6816, 7672, 7680, 7840, 7904, 11008, 12032, 13056, 13057, 14164, 14208, 14728, 15104, 15232, 15240, 16128, 16256, 16320, 17568, 20224, 20236, 20992, 22176, 23040, 24064, 25760], [70144, 102912, 104096, 111360, 119296, 174848, 207616, 240384, 241408, 244616, 255136, 348672, 374656, 381440, 382624, 414208, 414209, 441216, 449024, 454784, 462592, 473984, 477448, 478976, 479744, 481792, 495360, 505728, 506752, 507776, 507840, 511744, 512512, 514560, 515584, 575520, 645664, 743944, 747616, 773664, 811012, 829696, 843780, 844964, 846080, 846112, 878880, 911648, 912672, 929920, 946177, 946304, 962688, 979072, 997440, 1013824, 1118720, 1151488, 1159504, 1159936, 1167872, 1223424, 1237152, 1269920, 1302688, 1397248, 1430016, 1643008, 1675776, 1684224, 1836192]]
def trBad7 : List Nat := [104096,207616,240384,241408,244616,255136,374656,382624,441216,473984,495360,505728,506752,507776,507840,511744,512512,514560,515584,645664,773664,844964,878880,911648,912672,1159504,1269920,1302688]
def trObsTable : List (Nat×Nat×List Nat) := [(0,0,[]),(1,0,[]),(2,0,[]),(2,1,[]),(3,0,[]),(3,4,[]),(3,6,[]),(4,0,[15]),(4,12,[]),(4,30,[]),(4,32,[]),(4,44,[]),(4,48,[]),(4,56,[]),(5,160,[]),(5,224,[]),(5,236,[]),(5,368,[]),(5,432,[]),(5,496,[]),(5,504,[]),(5,512,[15,23]),(5,672,[]),(5,736,[]),(5,768,[15]),(5,896,[15]),(5,960,[15]),(6,1184,[]),(6,3440,[]),(6,3840,[15]),(6,4608,[15,23,43,51]),(6,5792,[]),(6,6656,[15,23]),(6,6816,[]),(6,7672,[]),(6,7680,[15,23]),(6,7840,[]),(6,7904,[]),(6,11008,[15]),(6,12032,[15]),(6,13056,[15,51]),(6,13057,[]),(6,14164,[]),(6,14208,[15]),(6,14728,[]),(6,15104,[15]),(6,15232,[15]),(6,15240,[]),(6,16128,[15]),(6,16256,[15]),(6,16320,[15]),(6,17568,[]),(6,20224,[15]),(6,20236,[]),(6,20992,[15,23,43]),(6,22176,[]),(6,23040,[15,23]),(6,24064,[15,23]),(6,25760,[]),(7,104096,[]),(7,207616,[15,113]),(7,240384,[15]),(7,241408,[15]),(7,244616,[]),(7,255136,[]),(7,374656,[15]),(7,382624,[]),(7,441216,[15]),(7,473984,[15,113]),(7,495360,[15]),(7,505728,[15]),(7,506752,[15]),(7,507776,[15]),(7,507840,[15]),(7,511744,[15]),(7,512512,[15,23,43]),(7,514560,[15,23]),(7,515584,[15,23]),(7,645664,[23]),(7,773664,[23]),(7,844964,[]),(7,878880,[27,101]),(7,911648,[27]),(7,912672,[27]),(7,1159504,[]),(7,1269920,[39,89]),(7,1302688,[39])]

def trM (n:Nat):List Nat:=trMasks[n]?.getD []
def trObs (n m:Nat):List Nat:=((trObsTable.find? fun q=>q.1==n && q.2.1==m).getD (0,0,[])).2.2
def trSet (n a:Nat):Finset (Fin n):=univ.filter fun i=>a.testBit i.val=true
def trInd (n m a:Nat):Prop:=∀ i j:Fin n,i∈trSet n a→j∈trSet n a→tcMask m i j=false
def trIndDec (n m a:Nat):Decidable (trInd n m a):=by unfold trInd;infer_instance
def trDeg (n m:Nat) (i:Fin n):Nat:=((univ:Finset (Fin n)).filter fun j=>tcMask m i j=true).card
def trGuard (n m p:Nat):Bool:=
  @decide _ (trIndDec n m p) && decide ((trSet n p).card≤4 ∧ ∀ i:Fin n,trDeg n m i+(p.testBit i.val).toNat≤4) &&
    (trObs n m).all (fun a=>decide (a &&& p≠0))
def trObsOK (n m a:Nat):Prop:=(trSet n a).card=4 ∧ trInd n m a
def trObsOKDec (n m a:Nat):Decidable (trObsOK n m a):=by unfold trObsOK trInd;infer_instance
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
theorem trObsAll : ∀ n:Fin 8,(trM n.val).all (fun m=>
    (trObs n.val m).all (fun a=>@decide _ (trObsOKDec n.val m a)))=true:=by decide
theorem trObsSound (n:Nat) (hn:n≤7) (m:Nat) (hm:m∈trM n) (a:Nat) (ha:a∈trObs n m):trObsOK n m a:=by
  have H:=trObsAll ⟨n,by omega⟩
  exact @of_decide_eq_true _ (trObsOKDec n m a) (List.all_eq_true.mp (List.all_eq_true.mp H m hm) a ha)
def trGood (n m p q c:Nat):Prop:=
  q∈trM (n+1) ∧ Function.Injective (tcPerm (n+1) c) ∧
  ∀ i j:Fin (n+1),tcModel m (fun z:Fin n=>p.testBit z.val) i j=tcMask q (tcPerm (n+1) c i) (tcPerm (n+1) c j)
def trGoodDec (n m p q c:Nat):Decidable (trGood n m p q c):=by unfold trGood Function.Injective;infer_instance
def trGoodB (n m p q c:Nat):Bool:=@decide _ (trGoodDec n m p q c)
def trCert (R:List (Nat×Nat×Nat)) (p:Nat):Nat×Nat:=((R.find? fun r=>r.1==p).getD (0,0,0)).2
def trCell (n m:Nat) (R:List (Nat×Nat×Nat)):Prop:=
  (List.finRange (2^n)).all (fun p=>!(trGuard n m p.val) || trGoodB n m p.val (trCert R p.val).1 (trCert R p.val).2)=true
theorem trCellSound (n m:Nat) (R:List (Nat×Nat×Nat)) (h:trCell n m R) (p:Fin (2^n))
    (hp:trGuard n m p.val=true):
    ∃ q∈trM (n+1),∃ e:Fin (n+1)≃Fin (n+1),
    ∀ i j:Fin (n+1),tcModel m (fun z:Fin n=>p.val.testBit z.val) i j=tcMask q (e i) (e j):=by
  have hh:=List.all_eq_true.mp h p (by simp)
  simp [hp] at hh
  obtain ⟨ha,hi,he⟩:=@of_decide_eq_true _ (trGoodDec ..) hh
  exact ⟨_,ha,Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi),he⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_0_0:trCell 0 0 [(0,0,0)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
theorem trOrder0 (m:Nat) (hm:m∈trM 0):∃ R,trCell 0 m R:=by
  change m∈[0] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  exact ⟨_,trCell_0_0⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_1_0:trCell 1 0 [(0,0,2),(1,1,2)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
theorem trOrder1 (m:Nat) (hm:m∈trM 1):∃ R,trCell 1 m R:=by
  change m∈[0] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  subst m
  exact ⟨_,trCell_1_0⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_2_0:trCell 2 0 [(0,0,21),(1,4,19),(2,4,21),(3,6,21)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_2_1:trCell 2 1 [(0,4,7),(1,6,11),(2,6,15)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
theorem trOrder2 (m:Nat) (hm:m∈trM 2):∃ R,trCell 2 m R:=by
  change m∈[0,1] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact ⟨_,trCell_2_0⟩
  · exact ⟨_,trCell_2_1⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_3_0:trCell 3 0 [(0,0,228),(1,32,210),(2,32,216),(3,48,201),(4,32,228),(5,48,225),(6,48,228),(7,56,228)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_3_1:trCell 3 4 [(0,32,120),(1,12,228),(2,48,156),(3,44,216),(4,48,180),(5,44,228)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_3_2:trCell 3 6 [(0,48,57),(1,44,114),(2,44,120),(3,30,228),(4,56,180)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
theorem trOrder3 (m:Nat) (hm:m∈trM 3):∃ R,trCell 3 m R:=by
  change m∈[0,4,6] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl
  · exact ⟨_,trCell_3_0⟩
  · exact ⟨_,trCell_3_1⟩
  · exact ⟨_,trCell_3_2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_4_0:trCell 4 0 [(1,512,2778),(2,512,2790),(3,768,2642),(4,512,2830),(5,768,2702),(6,768,2710),(7,896,2586),(8,512,2930),(9,768,2902),(10,768,2910),(11,896,2886),(12,768,2930),(13,896,2926),(14,896,2930),(15,960,2930)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_4_1:trCell 4 12 [(0,160,586),(1,224,714),(2,224,1022),(3,368,1398),(4,224,1102),(5,368,1478),(8,224,1210),(10,368,1790),(12,368,1830)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_4_2:trCell 4 30 [(0,432,586),(1,496,294),(2,496,298),(3,504,1398),(4,496,486),(8,496,586),(12,504,1830)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_4_3:trCell 4 32 [(0,512,1830),(1,160,2926),(2,160,2930),(3,224,2930),(4,768,2230),(5,672,2826),(6,672,2830),(7,736,2830),(8,768,2430),(9,672,2926),(10,672,2930),(11,736,2930)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_4_4:trCell 4 44 [(0,672,586),(1,368,978),(2,368,1190),(3,236,2930),(4,736,1102),(5,496,1478),(8,736,1210),(10,496,1790)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_4_5:trCell 4 48 [(0,768,1210),(1,224,2402),(2,672,1790),(3,368,2910),(4,672,1830),(5,368,2930),(6,432,2930),(7,496,2930),(8,896,2430),(9,736,2402)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_4_6:trCell 4 56 [(0,896,586),(1,736,1778),(2,736,1790),(3,496,2386),(4,736,1830),(5,496,2426),(6,496,2430),(7,504,2930),(8,960,2430)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
theorem trOrder4 (m:Nat) (hm:m∈trM 4):∃ R,trCell 4 m R:=by
  change m∈[0,12,30,32,44,48,56] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,trCell_4_0⟩
  · exact ⟨_,trCell_4_1⟩
  · exact ⟨_,trCell_4_2⟩
  · exact ⟨_,trCell_4_3⟩
  · exact ⟨_,trCell_4_4⟩
  · exact ⟨_,trCell_4_5⟩
  · exact ⟨_,trCell_4_6⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_5_0:trCell 5 160 [(0,4608,15240),(1,1184,44790),(2,6656,17850),(3,17568,40920),(4,6656,21150),(5,17568,43140),(6,11008,26340),(7,25760,41850),(8,6656,21870),(9,17568,43680),(10,11008,27060),(11,25760,42390),(16,6656,23010),(17,17568,44790),(20,11008,30390),(21,25760,44610),(24,11008,30750),(25,25760,44790)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_5_1:trCell 5 224 [(0,6656,7465),(1,17568,14980),(2,17568,15000),(3,13057,44300),(4,3840,30390),(5,5792,30170),(6,5792,30180),(7,14728,44185),(8,3840,30750),(9,5792,30710),(10,5792,30720),(11,14728,44725),(16,7680,23010),(20,12032,30390),(24,12032,30750)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_5_2:trCell 5 236 [(0,6816,7465),(1,7840,2975),(2,7840,3525),(3,7904,8530),(4,7840,5805),(5,7904,11860),(8,7840,6355),(10,7904,12770),(16,7840,7465),(20,7904,15050),(24,7904,15240)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_5_3:trCell 5 368 [(0,11008,7465),(1,5792,12820),(2,5792,15000),(3,3440,44790),(4,25760,6025),(5,14728,17680),(6,14728,19860),(7,20236,43350),(8,12032,14150),(9,7840,21855),(16,12032,15240),(18,7840,22950),(24,14208,30750)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_5_4:trCell 5 432 [(0,13056,15240),(1,13057,15240),(2,15104,12270),(3,14728,26310),(4,15104,12300),(5,14728,26340),(6,15232,26340),(7,15240,26340),(8,15104,14160),(9,14728,29670),(16,15104,15240),(17,14728,30750),(24,15232,30750),(25,15240,30750)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_5_5:trCell 5 496 [(0,15104,7465),(1,14728,7425),(2,22176,15000),(3,20236,30300),(4,22176,15060),(5,20236,30390),(6,15240,19860),(7,14164,44400),(8,14208,15240),(9,7904,30710),(16,16128,15240),(24,16256,30750)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_5_6:trCell 5 504 [(0,15232,7465),(1,15240,7425),(2,15240,7435),(3,14164,15140),(4,15240,7465),(5,14164,15230),(6,14164,15240),(7,7672,44790),(8,16256,6385),(16,16256,7465),(24,16320,30750)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_5_7:trCell 5 512 [(1,4608,44750),(2,4608,44760),(3,6656,44725),(4,4608,44790),(5,6656,44785),(6,6656,44790),(7,7680,44790),(9,20992,43670),(10,20992,43680),(11,23040,43645),(12,20992,43710),(13,23040,43705),(14,23040,43710),(15,24064,43710),(17,20992,44750),(18,20992,44760),(19,23040,44725),(20,20992,44790),(21,23040,44785),(22,23040,44790),(23,24064,44790)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_5_8:trCell 5 672 [(0,20992,15240),(1,17568,30710),(2,11008,20580),(3,5792,43680),(4,11008,22830),(5,5792,44790),(6,6816,44790),(7,7840,44790),(8,23040,21870),(9,25760,36085),(10,15104,27060),(11,22176,43680),(16,23040,23010),(17,25760,38305),(20,15104,30390),(21,22176,44790)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_5_9:trCell 5 736 [(0,23040,7465),(1,25760,22935),(2,25760,22950),(3,14728,38245),(4,12032,22830),(5,7840,38125),(6,7840,38130),(7,7904,44790),(8,20224,30750),(9,22176,30710),(10,22176,30720),(11,15240,44725),(16,24064,23010),(20,16128,30390)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_5_10:trCell 5 768 [(1,6656,38055),(2,6656,38070),(3,3840,44790),(4,20992,30390),(5,11008,44605),(6,11008,44610),(7,12032,44610),(8,20992,30750),(9,11008,44785),(10,11008,44790),(11,12032,44790),(12,13056,44790),(13,15104,44785),(14,15104,44790),(15,16128,44790),(17,23040,38055),(18,23040,38070),(19,20224,44790)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_5_11:trCell 5 896 [(1,7680,38055),(2,23040,30300),(3,12032,37820),(4,23040,30390),(5,12032,37910),(6,15104,37920),(7,14208,44400),(8,23040,30750),(9,12032,38270),(10,15104,38280),(11,14208,44760),(12,15104,38310),(13,14208,44790),(14,15232,44790),(15,16256,44790),(17,24064,38055)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_5_12:trCell 5 960 [(1,24064,30280),(2,24064,30300),(3,16128,37820),(4,24064,30390),(5,16128,37910),(6,16128,37920),(7,16256,37705),(8,24064,30750),(9,16128,38270),(10,16128,38280),(11,16256,38245),(12,16128,38310),(13,16256,38305),(14,16256,38310),(15,16320,44790)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
theorem trOrder5 (m:Nat) (hm:m∈trM 5):∃ R,trCell 5 m R:=by
  change m∈[160,224,236,368,432,496,504,512,672,736,768,896,960] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,trCell_5_0⟩
  · exact ⟨_,trCell_5_1⟩
  · exact ⟨_,trCell_5_2⟩
  · exact ⟨_,trCell_5_3⟩
  · exact ⟨_,trCell_5_4⟩
  · exact ⟨_,trCell_5_5⟩
  · exact ⟨_,trCell_5_6⟩
  · exact ⟨_,trCell_5_7⟩
  · exact ⟨_,trCell_5_8⟩
  · exact ⟨_,trCell_5_9⟩
  · exact ⟨_,trCell_5_10⟩
  · exact ⟨_,trCell_5_11⟩
  · exact ⟨_,trCell_5_12⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_0:trCell 6 1184 [(0,70144,114381),(1,102912,131193),(2,102912,203247),(3,575520,488577),(4,102912,211605),(5,575520,494919),(6,575520,523749),(7,1836192,742185),(8,102912,213369),(9,575520,496683),(10,575520,525513),(11,1836192,743655),(16,102912,217611),(17,575520,502941),(20,575520,536013),(21,1836192,752055),(24,575520,537189),(25,1836192,752937),(32,102912,232029),(34,575520,575001),(36,575520,579243),(38,1836192,795291),(40,575520,580419),(42,1836192,796173),(48,575520,584577),(52,1836192,800373),(56,1836192,800667)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_1:trCell 6 3440 [(0,207616,114381),(1,240384,37323),(2,240384,41451),(3,241408,125781),(4,240384,55899),(5,241408,169083),(6,241408,173205),(7,374656,389295),(8,240384,95805),(9,255136,76599),(16,240384,99933),(18,255136,82797),(24,241408,201021),(32,240384,114381),(36,255136,111735),(40,241408,229959),(48,241408,232029),(56,374656,467271)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_2:trCell 6 3840 [(1,119296,451749),(2,119296,451761),(3,111360,670245),(4,119296,466683),(5,174848,583935),(6,174848,583947),(7,462592,785199),(8,119296,467271),(9,174848,584523),(10,174848,584535),(11,462592,785493),(12,111360,699825),(13,462592,800661),(14,462592,800667),(15,495360,800667),(17,381440,451749),(18,381440,451761),(19,1159936,670245),(36,381440,466683),(40,381440,467271),(44,1159936,699825)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_3:trCell 6 4608 [(1,70144,800661),(2,70144,800667),(3,102912,800667),(5,1118720,750387),(6,1118720,750393),(7,1151488,750393),(9,1118720,779787),(10,1118720,779793),(11,1151488,779793),(13,1643008,763029),(14,1643008,763035),(15,1675776,763035),(17,1118720,785961),(18,1118720,785967),(19,1151488,785967),(21,1643008,769203),(22,1643008,769209),(23,1675776,769209),(33,1118720,800661),(34,1118720,800667),(35,1151488,800667),(41,1643008,798603),(42,1643008,798609),(43,1675776,798609),(49,1643008,800661),(50,1643008,800667),(51,1675776,800667)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_4:trCell 6 5792 [(0,348672,114381),(1,174848,183363),(2,174848,227199),(3,104096,800667),(4,829696,80565),(5,462592,399207),(6,477448,298389),(7,1159504,766851),(8,829696,95859),(9,477448,328647),(10,462592,443919),(11,1159504,782145),(16,381440,217317),(17,240384,300717),(20,454784,435513),(21,645664,519207),(32,381440,232029),(34,240384,345135),(40,454784,465213),(42,645664,578025),(48,449024,349671)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_5:trCell 6 6656 [(1,102912,699771),(2,1118720,346857),(3,575520,797895),(4,1118720,347025),(5,575520,798021),(6,811012,795291),(7,843780,795291),(9,119296,697713),(10,348672,578025),(11,829696,796173),(12,348672,578109),(13,829696,796257),(14,929920,793863),(15,962688,793863),(17,119296,699771),(18,348672,584199),(19,829696,800289),(20,348672,584283),(21,829696,800373),(22,929920,800037),(23,962688,800037),(33,1151488,699771),(41,1167872,697713),(49,1167872,699771)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_6:trCell 6 6816 [(0,414208,232029),(1,414209,232029),(2,479744,174825),(3,477448,390915),(4,479744,181083),(5,477448,399231),(6,481792,263067),(7,747616,495621),(8,479744,211071),(9,477448,443919),(10,481792,307167),(11,747616,525609),(16,479744,217329),(17,477448,452277),(20,481792,317541),(21,747616,536025),(32,479744,232029),(33,477448,467271),(40,481792,347529),(41,747616,580419),(48,481792,349671),(49,747616,584577)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_7:trCell 6 7672 [(0,473984,114381),(1,506752,55845),(2,506752,55857),(3,507776,55809),(4,506752,55899),(5,507776,55893),(6,507776,55899),(7,507840,389295),(8,506752,95859),(16,506752,99975),(24,507776,83511),(32,506752,114381),(40,507776,112323),(48,507776,114381),(56,507840,467271)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_8:trCell 6 7680 [(1,1151488,346827),(2,1151488,346857),(3,843780,694263),(4,1151488,347025),(5,843780,694431),(6,843780,694449),(7,946177,792549),(9,381440,578007),(10,381440,578025),(11,454784,692883),(12,381440,578109),(13,454784,693009),(14,454784,693021),(15,997440,791463),(17,381440,584181),(18,381440,584199),(19,454784,699057),(20,381440,584283),(21,454784,699183),(22,454784,699195),(23,997440,799695)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_9:trCell 6 7840 [(0,479744,114381),(1,477448,114327),(2,1223424,227199),(3,1159504,459999),(4,1223424,229383),(5,1159504,464325),(6,747616,193095),(7,844964,795291),(8,449024,229929),(9,255136,580371),(10,478976,443919),(11,382624,577977),(16,449024,232029),(17,255136,584571),(20,478976,452277),(21,382624,584277),(32,512512,232029),(40,514560,347529),(48,514560,349671)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_10:trCell 6 7904 [(0,481792,114381),(1,747616,113985),(2,747616,114003),(3,844964,75213),(4,478976,82245),(5,382624,317187),(6,382624,317199),(7,244616,670041),(8,478976,112233),(9,382624,347469),(10,382624,347481),(11,244616,699735),(16,514560,99681),(20,511744,452277),(32,514560,114381),(40,511744,467271),(48,515584,349671)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_11:trCell 6 11008 [(1,575520,467217),(2,348672,318045),(3,174848,786219),(4,348672,347025),(5,174848,800667),(6,207616,800667),(7,240384,800667),(8,1643008,213507),(9,1836192,664839),(10,929920,398307),(11,1237152,767697),(12,929920,427287),(13,1237152,782145),(14,1269920,782145),(15,1302688,782145),(17,829696,570075),(18,479744,452151),(19,1223424,786219),(33,829696,584523),(36,479744,466683),(37,1223424,800667),(49,846080,584523)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_12:trCell 6 12032 [(1,829696,349227),(2,829696,349251),(3,462592,583809),(4,381440,347025),(5,240384,699525),(6,240384,699531),(7,241408,800667),(8,1167872,347613),(9,1237152,465159),(10,1237152,465171),(11,743944,798519),(12,1159936,460509),(13,645664,697761),(14,645664,697767),(15,773664,798609),(17,449024,584181),(18,449024,584199),(19,478976,583809),(36,512512,466683)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_13:trCell 6 13056 [(1,811012,349665),(2,811012,349671),(3,111360,800667),(5,929920,527829),(6,929920,527835),(7,1159936,762741),(9,929920,528123),(10,929920,528129),(11,1159936,763035),(13,946304,528123),(14,946304,528129),(15,1684224,763035),(17,929920,570165),(18,929920,570171),(19,1159936,786261),(33,929920,584571),(34,929920,584577),(35,1159936,800667),(49,946304,584571),(50,946304,584577),(51,1684224,800667)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_14:trCell 6 13057 [(0,811012,114381),(1,111360,212421),(2,111360,212457),(4,843780,76455),(5,462592,174543),(6,462592,174573),(8,843780,76749),(9,462592,175131),(10,462592,175161),(12,946177,528129),(13,743944,508917),(14,743944,508935),(16,843780,99975),(17,462592,200415),(18,462592,200445),(32,843780,114381),(33,462592,229227),(34,462592,229257),(48,946177,584577),(49,743944,584181),(50,743944,584199)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_15:trCell 6 14164 [(0,878880,114381),(1,441216,57147),(2,441216,94809),(3,244616,94419),(4,911648,76449),(5,505728,174885),(8,911648,76743),(9,505728,175179),(12,912672,194385),(13,507776,391269),(16,911648,99975),(18,505728,217245),(32,911648,114381),(34,505728,231651),(48,912672,232029),(50,507776,466557)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_16:trCell 6 14208 [(1,454784,217221),(2,454784,231651),(3,241408,583809),(4,846080,349377),(5,645664,451929),(6,645664,466347),(7,374656,800373),(8,846080,349671),(9,645664,452811),(10,645664,467229),(11,374656,800667),(12,846112,349671),(13,441216,671007),(14,441216,699825),(15,505728,800667),(17,514560,452127),(34,514560,466557)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_17:trCell 6 14728 [(0,929920,114381),(1,462592,110955),(2,1237152,90399),(3,1159504,343431),(4,1237152,90525),(5,1159504,343599),(6,743944,306285),(7,844964,522033),(8,1159936,213507),(10,645664,191919),(12,645664,192003),(14,441216,391293),(16,454784,99975),(17,241408,466533),(24,478976,201159),(32,962688,114381),(33,495360,466533),(48,997440,467271),(49,773664,584181)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_18:trCell 6 15104 [(1,843780,349665),(2,929920,231651),(3,462592,699825),(4,1397248,347025),(5,1237152,579573),(6,1269920,579579),(7,645664,798021),(8,1397248,347613),(9,1237152,580455),(10,1269920,580461),(11,645664,798609),(12,946304,427287),(13,846112,796257),(14,878880,796257),(15,911648,796257),(17,454784,584571),(18,481792,584199),(19,478976,699825),(33,962688,584571),(49,979072,584571)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_19:trCell 6 15232 [(1,946177,232029),(2,946304,231651),(3,743944,466557),(4,946304,231735),(5,743944,466683),(6,878880,348705),(7,441216,800037),(8,946304,232029),(9,743944,467271),(10,878880,349587),(11,441216,800625),(12,878880,349671),(13,441216,800667),(14,473984,800667),(15,506752,800667),(17,997440,570171),(33,997440,584577),(49,1013824,584577)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_20:trCell 6 15240 [(0,946304,114381),(1,743944,114327),(2,846112,194271),(3,844964,349539),(4,846112,194397),(5,844964,349665),(6,441216,175203),(7,244616,800667),(8,1684224,213507),(10,911648,194271),(12,911648,194397),(14,506752,391293),(16,979072,99975),(17,773664,335163),(32,979072,114381),(33,773664,349569),(48,1013824,467271),(49,912672,584523)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_21:trCell 6 16128 [(1,962688,231627),(2,962688,231651),(3,495360,699825),(4,1430016,347025),(5,1302688,579573),(6,1302688,579579),(7,773664,697179),(8,1430016,347613),(9,1302688,580455),(10,1302688,580461),(11,773664,697767),(12,1684224,460509),(13,911648,695409),(14,911648,695415),(15,912672,796257),(17,514560,584181),(18,514560,584199),(19,511744,699825)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_22:trCell 6 16256 [(1,997440,113985),(2,979072,231651),(3,773664,466167),(4,979072,231735),(5,773664,466335),(6,911648,348705),(7,505728,699195),(8,979072,232029),(9,773664,467217),(10,911648,349587),(11,505728,699783),(12,911648,349671),(13,505728,699825),(14,506752,699825),(15,507776,800667),(17,515584,584181)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_23:trCell 6 16320 [(1,1013824,113985),(2,1013824,114003),(3,912672,348519),(4,1013824,114087),(5,912672,348687),(6,912672,348705),(7,507776,583605),(8,1013824,114381),(9,912672,349569),(10,912672,349587),(11,507776,584487),(12,912672,349671),(13,507776,584571),(14,507776,584577),(15,507840,800667)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_24:trCell 6 17568 [(0,1118720,114381),(1,575520,200415),(2,575520,229257),(3,414209,799899),(4,119296,211605),(5,174848,401559),(6,174848,459207),(7,477448,799695),(8,119296,213369),(9,174848,402735),(10,174848,460383),(11,477448,800577),(16,1151488,217611),(17,843780,536163),(20,829696,435171),(21,1237152,636807),(24,829696,436347),(25,1237152,637689),(32,1151488,232029),(34,843780,579411),(36,829696,463995),(38,1237152,694449),(40,829696,465171),(42,1237152,695331)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_25:trCell 6 20224 [(1,1167872,451749),(2,1167872,451761),(3,1159936,569403),(4,1167872,466683),(5,1223424,583935),(6,1223424,583947),(7,478976,785199),(8,1167872,467271),(9,1223424,584523),(10,1223424,584535),(11,478976,785493),(12,1159936,584577),(13,478976,800661),(14,478976,800667),(15,511744,800667),(17,1430016,451749),(18,1430016,451761),(19,1684224,670245),(36,1430016,466683),(40,1430016,467271),(44,1684224,699825)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_26:trCell 6 20236 [(0,1269920,114381),(1,645664,79701),(2,645664,80013),(3,374656,300507),(4,645664,94971),(5,382624,75423),(8,645664,95859),(10,382624,76623),(12,374656,345261),(16,1302688,99207),(17,773664,199407),(18,773664,200007),(19,505728,401349),(32,1302688,114381),(36,773664,229371),(40,773664,229971),(44,505728,460509)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_27:trCell 6 20992 [(1,1118720,584181),(2,1118720,584199),(3,119296,800667),(5,348672,785961),(6,348672,785967),(7,381440,785967),(9,348672,800661),(10,348672,800667),(11,381440,800667),(12,414208,800667),(13,479744,800661),(14,479744,800667),(15,512512,800667),(17,1643008,670371),(18,1643008,670383),(19,1167872,785967),(21,1397248,785961),(22,1397248,785967),(23,1430016,785967),(33,1643008,699771),(34,1643008,699783),(35,1167872,800667),(41,1397248,800661),(42,1397248,800667),(43,1430016,800667)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_28:trCell 6 22176 [(0,1397248,114381),(1,1237152,216927),(2,1237152,231651),(3,1159504,584535),(4,846080,200559),(5,645664,317523),(6,747616,435183),(7,382624,785961),(8,846080,229971),(9,747616,465159),(10,645664,347529),(11,382624,800667),(16,1430016,217317),(17,1302688,334281),(20,979072,435513),(21,911648,536013),(32,1430016,232029),(34,1302688,349587),(40,979072,465213),(42,911648,580419)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_29:trCell 6 23040 [(1,1151488,584181),(2,1643008,466557),(3,829696,699399),(4,1643008,466683),(5,829696,699525),(6,929920,699195),(7,454784,800037),(9,381440,697713),(10,479744,697725),(11,449024,800625),(12,479744,697767),(13,449024,800667),(14,481792,800667),(15,514560,800667),(17,1167872,584181),(18,1397248,584199),(19,846080,800289),(20,1397248,584283),(21,846080,800373),(22,946304,800037),(23,979072,800037),(33,1675776,699771),(41,1430016,697713)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_30:trCell 6 24064 [(1,1675776,466533),(2,1675776,466557),(3,962688,699057),(4,1675776,466683),(5,962688,699183),(6,962688,699195),(7,997440,698853),(9,512512,697713),(10,512512,697725),(11,514560,697677),(12,512512,697767),(13,514560,697761),(14,514560,697767),(15,515584,800667),(17,1430016,584181),(18,1430016,584199),(19,979072,699057),(20,1430016,584283),(21,979072,699183),(22,979072,699195),(23,1013824,799695)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem trCell_6_31:trCell 6 25760 [(0,1643008,114381),(1,1836192,349569),(2,829696,227199),(3,477448,694947),(4,829696,229383),(5,477448,697173),(6,240384,459207),(7,255136,800667),(8,1167872,213369),(9,1237152,331005),(10,1223424,460383),(11,747616,798519),(16,1167872,217611),(17,1237152,335163),(20,1223424,466683),(21,747616,800661),(24,846080,436347),(25,846112,537189),(32,1675776,232029),(34,962688,460047),(36,962688,464331),(38,1302688,694449)] :=by unfold trCell; decide

set_option maxHeartbeats 4000000 in
theorem trOrder6 (m:Nat) (hm:m∈trM 6):∃ R,trCell 6 m R:=by
  change m∈[1184,3440,3840,4608,5792,6656,6816,7672,7680,7840,7904,11008,12032,13056,13057,14164,14208,14728,15104,15232,15240,16128,16256,16320,17568,20224,20236,20992,22176,23040,24064,25760] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,trCell_6_0⟩
  · exact ⟨_,trCell_6_1⟩
  · exact ⟨_,trCell_6_2⟩
  · exact ⟨_,trCell_6_3⟩
  · exact ⟨_,trCell_6_4⟩
  · exact ⟨_,trCell_6_5⟩
  · exact ⟨_,trCell_6_6⟩
  · exact ⟨_,trCell_6_7⟩
  · exact ⟨_,trCell_6_8⟩
  · exact ⟨_,trCell_6_9⟩
  · exact ⟨_,trCell_6_10⟩
  · exact ⟨_,trCell_6_11⟩
  · exact ⟨_,trCell_6_12⟩
  · exact ⟨_,trCell_6_13⟩
  · exact ⟨_,trCell_6_14⟩
  · exact ⟨_,trCell_6_15⟩
  · exact ⟨_,trCell_6_16⟩
  · exact ⟨_,trCell_6_17⟩
  · exact ⟨_,trCell_6_18⟩
  · exact ⟨_,trCell_6_19⟩
  · exact ⟨_,trCell_6_20⟩
  · exact ⟨_,trCell_6_21⟩
  · exact ⟨_,trCell_6_22⟩
  · exact ⟨_,trCell_6_23⟩
  · exact ⟨_,trCell_6_24⟩
  · exact ⟨_,trCell_6_25⟩
  · exact ⟨_,trCell_6_26⟩
  · exact ⟨_,trCell_6_27⟩
  · exact ⟨_,trCell_6_28⟩
  · exact ⟨_,trCell_6_29⟩
  · exact ⟨_,trCell_6_30⟩
  · exact ⟨_,trCell_6_31⟩

theorem trTransition (n:Nat) (hn:n≤6) (m:Nat) (hm:m∈trM n) (p:Fin (2^n)) (hp:trGuard n m p.val=true):
    ∃ q∈trM (n+1),∃ e:Fin (n+1)≃Fin (n+1),
    ∀ i j:Fin (n+1),tcModel m (fun z:Fin n=>p.val.testBit z.val) i j=tcMask q (e i) (e j):=by
  have H:∀ n:Fin 7,∀ m:Nat,m∈trM n.val→∃ R,trCell n.val m R:=by
    intro n
    fin_cases n
    · exact trOrder0
    · exact trOrder1
    · exact trOrder2
    · exact trOrder3
    · exact trOrder4
    · exact trOrder5
    · exact trOrder6

  obtain ⟨R,hR⟩:=H ⟨n,by omega⟩ m hm
  exact trCellSound n m R hR p hp


def trEdge7 (m:Nat) (i j:Fin 10):Bool:=
  if i.val<3 || j.val<3 then false else tcMask m (Fin.ofNat 7 (i.val-3) : Fin 7) (Fin.ofNat 7 (j.val-3) : Fin 7)
def trMap7 (c:Nat) (i:Fin 10):Fin 10:=Fin.ofNat 10 (c/10^i.val)
def trGood7 (m c:Nat):Prop:=Function.Injective (trMap7 c) ∧ ∀ i j:Fin 10,i<j→
    (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→trEdge7 m (trMap7 c i) (trMap7 c j)=false
def trGood7Dec (m c:Nat):Decidable (trGood7 m c):=by unfold trGood7 Function.Injective;infer_instance
def trRows7 : List (Nat×Nat):=[(70144,2170398654),(102912,2107685439),(111360,2140876935),(119296,2104963587),(174848,2103948765),(348672,2150394876),(381440,2150437869),(414208,2104387965),(414209,2104387965),(449024,2130476958),(454784,2104739658),(462592,2130657849),(477448,2103657849),(478976,2130659847),(479744,2103467859),(481792,2103549768),(575520,2136504987),(743944,2130549678),(747616,2103749658),(811012,2105437986),(829696,2150438769),(843780,2105438769),(846080,2103956487),(846112,2103957486),(929920,2104738659),(946177,2104379658),(946304,2103659478),(962688,2104738659),(979072,2140368759),(997440,2103768549),(1013824,2130659748),(1118720,2103756498),(1151488,2107645389),(1159936,2140657938),(1167872,2106754398),(1223424,2130467958),(1237152,2104765398),(1397248,2103576498),(1430016,2150437869),(1643008,2150346879),(1675776,2150436879),(1684224,2140658937),(1836192,2143805769)]

def trLookup7 (m:Nat):Nat:=((trRows7.find? fun q=>q.1==m).getD (0,0)).2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trFinal7 : (trM 7).all (fun m=>trBad7.contains m || @decide _ (trGood7Dec m (trLookup7 m)))=true:=by decide
theorem trFinal7Sound (m:Nat) (hm:m∈trM 7):m∈trBad7∨∃ c,trGood7 m c:=by
  have h:=List.all_eq_true.mp trFinal7 m hm
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact Or.inl (List.contains_iff_mem.mp h)
  · exact Or.inr ⟨_,@of_decide_eq_true _ (trGood7Dec ..) h⟩

def trEdge8 (m p:Nat) (i j:Fin 11):Bool:=
  if i.val<3 || j.val<3 then false
  else tcModel m (fun z:Fin 7=>p.testBit z.val) (Fin.ofNat 8 (i.val-3)) (Fin.ofNat 8 (j.val-3))
def trMap8 (c:Nat) (i:Fin 10):Fin 11:=Fin.ofNat 11 (c/11^i.val)
def trEmbed8 (m p c:Nat):Prop:=Function.Injective (trMap8 c) ∧ ∀ i j:Fin 10,i<j→
    (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→trEdge8 m p (trMap8 c i) (trMap8 c j)=false
def trIso8 (m p:Nat) (k:Fin 14) (c:Nat):Prop:=Function.Injective (tcPerm 8 c)∧
    ∀ i j:Fin 8,tcModel m (fun z:Fin 7=>p.testBit z.val) i j=tcMask (txBase k) (tcPerm 8 c i) (tcPerm 8 c j)
def trGood8 (m p q c:Nat):Prop:=
    if q=0 then trEmbed8 m p c else q≤14∧trIso8 m p (Fin.ofNat 14 (q-1)) c
def trGood8Dec (m p q c:Nat):Decidable (trGood8 m p q c):=by unfold trGood8 trEmbed8 trIso8 Function.Injective;infer_instance
def trCell8 (m:Nat) (R:List (Nat×Nat×Nat)):Prop:=
  (List.finRange 128).all (fun p=>!(trGuard 7 m p.val) || @decide _ (trGood8Dec m p.val (trCert R p.val).1 (trCert R p.val).2))=true

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell0:trCell8 104096 [(0,0,5009935496),(1,0,4938623286),(2,0,4990437786),(3,0,5029437197),(4,0,5009935496),(5,0,5009935496),(6,0,4936955776),(7,0,5048618380),(8,0,5009868936),(9,0,4938552966),(10,0,4990435126),(11,0,5028970279),(16,0,4990392546),(17,0,4940150167),(20,0,4989516746),(21,0,5009323498),(32,0,5009866276),(34,0,4937172387),(40,0,5008844066),(42,0,4989676597),(48,0,4989455566),(64,0,5009935496),(68,0,5009935496),(72,0,5009868936),(80,0,4990392546),(84,0,4989516746),(96,0,5009866276),(104,0,5008844066),(112,0,4989455566)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell1:trCell8 207616 [(1,0,5026409416),(3,0,4937263016),(5,0,4937249586),(7,0,4942148557),(9,0,5015135846),(11,0,4940362356),(13,0,4938738536),(15,0,4990114639),(17,0,5009159646),(18,0,4936473956),(19,0,4989620786),(33,0,5028485646),(36,0,4936311586),(37,0,4989458416),(49,0,4989591526),(65,0,5026409416),(72,0,5008840216),(73,0,5015135846),(81,0,5009159646),(97,0,5028485646),(113,0,4989591526)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell2:trCell8 240384 [(1,0,5026409416),(2,0,4937263016),(3,0,4937263016),(4,0,4937249586),(5,0,4937249586),(6,0,4942163187),(7,0,5047879637),(8,0,5008840216),(9,0,5015135846),(10,0,4937302596),(11,0,4940362356),(12,0,5008840216),(13,0,4938738536),(14,0,4990114529),(15,0,4943518699),(17,0,5009159646),(18,0,4936473956),(19,0,4989620786),(33,0,5028485646),(36,0,4936311586),(37,0,4989458416),(49,0,4989591526),(72,0,5008840216)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell3:trCell8 241408 [(1,0,5125999546),(2,0,5125985026),(3,0,5028392476),(4,0,5125824096),(5,0,4942161977),(6,0,4942163187),(7,0,5047879637),(8,0,4940391616),(9,0,4940390406),(10,0,4940391616),(11,0,5028392476),(12,0,5009923606),(17,0,5009159646),(18,0,4989673806),(19,0,5028392476),(36,0,4942163187),(72,0,4940391616),(13,2,12304922),(14,2,12304915),(15,7,16204314)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell4:trCell8 244616 [(0,0,4948844776),(1,0,5126000876),(2,0,4936620366),(3,0,5126525321),(4,0,4936605736),(5,0,5126525320),(6,0,4990451239),(8,0,5126001206),(10,0,4990451239),(12,0,4990449909),(14,0,4990451239),(16,0,4990410916),(17,0,5126002208),(32,0,4990409586),(33,0,5126002207),(48,0,4990410916),(64,0,4948844776),(72,0,5126001206),(80,0,4990410916),(96,0,4990409586),(112,0,4990410916),(7,6,6851061),(49,6,7595077)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell5:trCell8 255136 [(0,0,5009864956),(1,0,5035917796),(2,0,4940136506),(3,0,4940187436),(4,0,4938525886),(5,0,4938563616),(6,0,4989938837),(7,0,4941747017),(8,0,5009891596),(9,0,5009159546),(10,0,4989673816),(11,0,4940136506),(16,0,5029364006),(17,0,5028485546),(20,0,4989514086),(21,0,4938525886),(24,0,4989589996),(25,0,4938525776),(32,0,5009864956),(34,0,5028325816),(36,0,5008840086),(38,0,4989938837),(64,0,5009864956),(72,0,5009891596),(80,0,5029364006),(88,0,4989589996),(96,0,5009864956)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell6:trCell8 374656 [(1,0,5125869096),(2,0,5125708166),(4,0,4937012316),(8,0,4937010986),(9,0,4938945058),(10,0,4937173487),(12,0,4937012316),(17,0,4938945058),(34,0,4937173487),(68,0,4937012316),(3,2,9925832),(5,2,10155096),(6,2,10212419),(7,10,9926280),(11,7,6852398),(13,7,6623078),(14,7,6565748),(15,11,15917265)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell7:trCell8 382624 [(0,0,4948709036),(1,0,5125865136),(2,0,4948709036),(3,0,5029438769),(4,0,4990395206),(5,0,5009938398),(6,0,4936955776),(8,0,5009868936),(9,0,4938552966),(10,0,4989673937),(11,0,5029438769),(16,0,4990392546),(17,0,4940150167),(20,0,4989514086),(21,0,5009938398),(32,0,5009866276),(34,0,4990408647),(40,0,5008841406),(42,0,4989673937),(64,0,4948709036),(68,0,4990395206),(80,0,4990392546),(84,0,4989514086),(96,0,5009866276),(7,1,12444432)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell8:trCell8 441216 [(1,0,4948552176),(2,0,4936620366),(3,0,4989767196),(4,0,4936605736),(5,0,4989752566),(6,0,4937171189),(8,0,4936444696),(9,0,4989591526),(10,0,4937172519),(12,0,4937173367),(14,0,4937171189),(17,0,4937278606),(33,0,4937277276),(49,0,4989767196),(66,0,4936620366),(7,7,2206708),(11,7,2207604),(13,5,2207660),(15,8,372652)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell9:trCell8 473984 [(1,0,4948552176),(3,0,4989767196),(5,0,4989752566),(7,0,4990290309),(9,0,4989591526),(11,0,4937318929),(13,0,4937317599),(15,0,4990290309),(17,0,4937278606),(33,0,4937277276),(49,0,4989767196),(65,0,4948552176),(81,0,4937278606),(97,0,4937277276),(113,0,4989767196)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell10:trCell8 495360 [(1,0,4938783996),(2,0,4937012436),(3,0,5048911156),(4,0,4938780126),(5,0,4938727346),(6,0,4936955786),(7,0,5047876976),(8,0,4938780006),(9,0,4938712716),(10,0,4936941156),(11,0,5028389816),(12,0,5009924936),(13,0,5009252786),(14,0,4989765626),(17,0,5009247536),(18,0,4989761696),(19,0,5047876976),(36,0,5047873036),(40,0,5028387196),(44,0,5009252786),(15,5,16433690)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell11:trCell8 505728 [(1,0,5125869096),(2,0,5125708166),(4,0,4937012316),(8,0,4937010986),(12,0,4937012316),(17,0,5125869098),(34,0,5125706837),(3,7,10413704),(5,3,10413081),(6,3,10441739),(7,11,10413585),(9,3,10412185),(10,3,10440843),(11,11,10412241),(13,8,6365093),(14,8,6336428),(15,12,16405018)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell12:trCell8 506752 [(1,0,4948552176),(2,0,4936620366),(3,0,4989767196),(4,0,4936605736),(5,0,4989752566),(6,0,4990451239),(8,0,4936444696),(9,0,4989591526),(10,0,4990451239),(12,0,4990449909),(14,0,4990451239),(17,0,4937278606),(33,0,4937277276),(49,0,4989767196),(7,8,2206708),(11,8,2207604),(13,8,2207660),(15,9,2207660)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell13:trCell8 507776 [(1,0,5126175216),(2,0,5125706836),(4,0,5125706946),(8,0,5125692426),(17,0,5126177878),(3,8,10442369),(5,8,10442257),(6,4,10441795),(7,12,10442306),(9,8,10440913),(10,4,10441347),(11,12,10441410),(12,4,10441235),(13,12,10441242),(14,9,6565804),(15,13,16434243)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell14:trCell8 507840 [(1,0,5126176546),(2,0,5126176656),(4,0,5126162136),(8,0,5126001206),(3,9,10442376),(5,9,10442320),(6,9,10442306),(7,13,10442376),(9,9,10441424),(10,9,10441410),(11,13,10441928),(12,9,10441242),(13,13,10441816),(14,13,10441795),(15,14,16434824)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell15:trCell8 511744 [(1,0,5126171266),(2,0,5126170056),(3,0,5047879636),(4,0,4948868756),(5,0,5009256776),(6,0,4989769616),(7,0,5047879636),(8,0,4949015166),(9,0,5009110366),(10,0,4989623206),(11,0,5028392476),(12,0,5009256776),(13,0,5009256776),(14,0,4989769616),(17,0,5009247536),(18,0,4989761696),(19,0,5047879636),(36,0,5047873036),(40,0,5028387196),(44,0,5009256776),(15,6,16406152)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell16:trCell8 512512 [(1,0,5125865136),(2,0,5125704206),(3,0,4939043556),(5,0,4937247056),(6,0,4939003976),(7,0,5047876976),(9,0,5028485776),(10,0,5028326056),(11,0,5028388606),(12,0,4937951386),(13,0,4937921856),(14,0,4936311346),(15,0,5067542357),(17,0,4989455786),(18,0,5008781906),(19,0,4940494126),(21,0,4938431076),(22,0,4936659636),(23,0,5047876976),(33,0,4989442466),(34,0,5008768586),(35,0,4942089996),(41,0,4938256716),(42,0,4936485276),(43,0,5028388606)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell17:trCell8 514560 [(1,0,5125998226),(2,0,5047747856),(3,0,5048040676),(4,0,5047733226),(5,0,5047879636),(6,0,4942068876),(7,0,4942068876),(9,0,4989588876),(10,0,4936485936),(11,0,4989632766),(12,0,4936324896),(13,0,4989471726),(14,0,4936446996),(15,0,5067542357),(17,0,4937274536),(18,0,4936687686),(19,0,4937273326),(20,0,4936688896),(21,0,4937274536),(22,0,4936446886),(23,0,5047745196),(33,0,4989588876),(41,0,4989588876)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell18:trCell8 515584 [(1,0,5048055306),(2,0,5048040676),(3,0,4942098026),(4,0,5047879636),(5,0,4942083506),(6,0,4942068876),(7,0,4942098026),(9,0,5067542357),(10,0,5067527727),(11,0,5067542357),(12,0,5067366687),(13,0,5067395947),(14,0,5067234907),(15,0,5067542357),(17,0,5048055306),(18,0,5048040676),(19,0,5048055306),(20,0,5047879636),(21,0,5047908896),(22,0,5047747856),(23,0,5048055306)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell19:trCell8 645664 [(1,0,4948520486),(2,0,4936778756),(3,0,4989925586),(4,0,4937277196),(5,0,4937277196),(6,0,4989836328),(9,0,4937249576),(10,0,4936781416),(11,0,4989928246),(16,0,4937274536),(17,0,4937274536),(18,0,4940230577),(19,0,5028392367),(20,0,4937277196),(21,0,4937277196),(22,0,4989836328),(33,0,4937246916),(41,0,4989471726),(68,0,4937277196),(7,2,14587923),(23,3,16418899)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell20:trCell8 773664 [(1,0,5125998226),(2,0,5125983706),(3,0,5028392366),(4,0,5125822776),(5,0,4942082780),(6,0,4942068150),(9,0,5009159656),(10,0,4989673816),(11,0,5028392366),(16,0,4940230566),(17,0,4940229356),(18,0,4940230566),(19,0,5028392366),(20,0,5009908966),(36,0,5125822777),(7,7,12523546),(21,3,12519514),(22,3,12519507),(23,8,16418906)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell21:trCell8 844964 [(0,0,4948548426),(1,0,4948548426),(2,0,4990408526),(3,0,5029266619),(4,0,4990395206),(5,0,5009778238),(8,0,4990405866),(9,0,5009949918),(10,0,4990408526),(11,0,5029266619),(16,0,4990392546),(17,0,5009953908),(20,0,4990395206),(21,0,5009778238),(24,0,4937013736),(25,0,5009949918),(32,0,4948548427),(34,0,4990408647),(36,0,4990395327),(64,0,4948548426),(66,0,4990408526),(68,0,4990395206),(96,0,5009870038),(98,0,5029415861),(100,0,5009914170)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell22:trCell8 878880 [(1,0,4948519166),(3,0,4989938896),(5,0,4937249586),(6,0,4936796056),(7,0,4989942886),(9,0,4937262556),(11,0,4989659428),(17,0,4937261226),(19,0,4937261828),(25,0,4937262556),(27,0,4989659428),(33,0,4937245596),(37,0,4989470406),(65,0,4948519166),(69,0,4937249586),(97,0,4937245596),(101,0,4989470406)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell23:trCell8 911648 [(1,0,4948519166),(2,0,4936792066),(3,0,4989938896),(5,0,4937249586),(6,0,4936796056),(7,0,4989942886),(8,0,4937262556),(9,0,4937262556),(10,0,4989673948),(16,0,4937261226),(17,0,4937261226),(18,0,4990408658),(24,0,4937262556),(25,0,4937262556),(26,0,4989673948),(33,0,4937245596),(37,0,4989470406),(11,3,14586131),(19,3,14582547),(27,4,16421139)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell24:trCell8 912672 [(1,0,5125879756),(2,0,5125718826),(5,0,5126353570),(6,0,5126353680),(8,0,5125821566),(9,0,4940311219),(10,0,4940296589),(16,0,5125821676),(17,0,4940150168),(18,0,4940135538),(24,0,5009896986),(3,5,12521754),(7,6,10433864),(11,8,12521754),(19,8,12518170),(25,4,12521754),(26,4,12521747),(27,9,16421146)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell25:trCell8 1159504 [(0,0,4936849076),(1,0,4938464776),(2,0,4990425686),(3,0,5028809107),(4,0,4936849076),(5,0,5009920756),(6,0,4936822676),(7,0,5048898011),(8,0,4990392446),(9,0,4940394957),(12,0,4989515316),(13,0,5009923779),(16,0,5009868816),(18,0,5028793147),(24,0,4989484726),(32,0,5009867486),(33,0,4938390586),(34,0,4990420366),(35,0,5028809107),(48,0,5008843946),(50,0,5028793147),(64,0,4936849076),(68,0,4936849076),(72,0,4990392446),(76,0,4989515316),(80,0,5009868816),(88,0,4989484726)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell26:trCell8 1269920 [(1,0,4948532606),(3,0,4937293266),(5,0,5015139706),(7,0,4989938947),(9,0,4937259036),(10,0,4936501906),(11,0,4989648736),(17,0,4937245716),(20,0,4936339536),(21,0,4989486366),(25,0,4989590216),(33,0,5015135716),(35,0,4940186666),(37,0,4938562846),(39,0,4989938947),(65,0,4948532606),(73,0,4937259036),(81,0,4937245716),(89,0,4989590216)]:=by unfold trCell8; decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem trEightCell27:trCell8 1302688 [(1,0,4948532606),(2,0,4937293266),(3,0,4937293266),(4,0,5008844076),(5,0,5015139706),(6,0,4989938837),(7,0,4941747017),(9,0,4937259036),(10,0,4936501906),(11,0,4989648736),(17,0,4937245716),(20,0,4936339536),(21,0,4989486366),(25,0,4989590216),(32,0,5008840086),(33,0,5015135716),(34,0,4937287946),(35,0,4940186666),(36,0,5008840086),(37,0,4938562846),(38,0,4989938837),(39,0,4941747017)]:=by unfold trCell8; decide

set_option maxHeartbeats 4000000 in
theorem trEightOrder (m:Nat) (hm:m∈trBad7):∃ R,trCell8 m R:=by
  change m∈[104096,207616,240384,241408,244616,255136,374656,382624,441216,473984,495360,505728,506752,507776,507840,511744,512512,514560,515584,645664,773664,844964,878880,911648,912672,1159504,1269920,1302688] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,trEightCell0⟩
  · exact ⟨_,trEightCell1⟩
  · exact ⟨_,trEightCell2⟩
  · exact ⟨_,trEightCell3⟩
  · exact ⟨_,trEightCell4⟩
  · exact ⟨_,trEightCell5⟩
  · exact ⟨_,trEightCell6⟩
  · exact ⟨_,trEightCell7⟩
  · exact ⟨_,trEightCell8⟩
  · exact ⟨_,trEightCell9⟩
  · exact ⟨_,trEightCell10⟩
  · exact ⟨_,trEightCell11⟩
  · exact ⟨_,trEightCell12⟩
  · exact ⟨_,trEightCell13⟩
  · exact ⟨_,trEightCell14⟩
  · exact ⟨_,trEightCell15⟩
  · exact ⟨_,trEightCell16⟩
  · exact ⟨_,trEightCell17⟩
  · exact ⟨_,trEightCell18⟩
  · exact ⟨_,trEightCell19⟩
  · exact ⟨_,trEightCell20⟩
  · exact ⟨_,trEightCell21⟩
  · exact ⟨_,trEightCell22⟩
  · exact ⟨_,trEightCell23⟩
  · exact ⟨_,trEightCell24⟩
  · exact ⟨_,trEightCell25⟩
  · exact ⟨_,trEightCell26⟩
  · exact ⟨_,trEightCell27⟩

theorem trFinal8 (m:Nat) (hm:m∈trBad7) (p:Fin 128) (hp:trGuard 7 m p.val=true):
    (∃ c,trEmbed8 m p.val c)∨(∃ k:Fin 14,∃ e:Fin 8≃Fin 8,
      ∀ i j:Fin 8,tcModel m (fun z:Fin 7=>p.val.testBit z.val) i j=tcMask (txBase k) (e i) (e j)):=by
  obtain ⟨R,hR⟩:=trEightOrder m hm
  have H:=List.all_eq_true.mp hR p (by simp)
  simp [hp] at H
  have h:=H
  unfold trGood8 at h
  split at h
  · exact Or.inl ⟨_,h⟩
  · exact Or.inr ⟨_,Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h.2.1),h.2.2⟩

end

section
open Finset SimpleGraph
open scoped Classical BigOperators

theorem trInducedProps {n m:Nat} (Q:SimpleGraph (Fin n)) (g:Fin m↪Fin n)
    (ht:Q.CliqueFree 3)
    (hα:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→A.card≤4)
    (hd:∀ i,Q.degree i≤4):
    (Q.comap g).CliqueFree 3 ∧
    (∀ A:Finset (Fin m),(Q.comap g).IsIndepSet (A:Set (Fin m))→A.card≤4) ∧
    ∀ i,(Q.comap g).degree i≤4:=by
  classical
  refine ⟨SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=Q) g).isContained ht,?_,?_⟩
  · intro A hA
    have hI:Q.IsIndepSet (A.map g:Set (Fin n)):=by
      intro x hx y hy hne had
      obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
      obtain ⟨j,hj,rfl⟩:=mem_map.mp hy
      exact hA hi hj (fun he=>hne (congrArg g he)) had
    have H:=hα _ hI
    rwa [card_map] at H
  · intro i
    have hsub:((Q.comap g).neighborFinset i).map g⊆Q.neighborFinset (g i):=by
      intro z hz
      obtain ⟨j,hj,rfl⟩:=mem_map.mp hz
      exact (Q.mem_neighborFinset _ _).mpr (((Q.comap g).mem_neighborFinset _ _).mp hj)
    have hle:=card_le_card hsub
    rw [card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at hle
    exact hle.trans (hd _)

set_option maxHeartbeats 2500000 in
theorem trGuardActual (n:Nat) (Q:SimpleGraph (Fin (n+1))) (g:Fin (n+1)↪Fin (n+1))
    (ht:Q.CliqueFree 3)
    (hα:∀ A:Finset (Fin (n+1)),Q.IsIndepSet (A:Set (Fin (n+1)))→A.card≤4)
    (hd:∀ i,Q.degree i≤4)
    (m:Nat) (hn:n≤7) (hm:m∈trM n) (p:Fin (2^n))
    (hmodel:∀ i j:Fin (n+1),tcModel m (fun z:Fin n=>p.val.testBit z.val) i j=true↔Q.Adj (g i) (g j)):
    trGuard n m p.val=true:=by
  classical
  let e:Fin n↪Fin (n+1):=Fin.castAddEmb 1
  let h:Fin n↪Fin (n+1):=e.trans g
  let v:=g (Fin.last n)
  have hBase (i j:Fin n):tcMask m i j=true↔Q.Adj (h i) (h j):=by
    have H:=hmodel (e i) (e j)
    simpa [e,h,tcModel,i.isLt,j.isLt] using H
  have hLast (i:Fin n):p.val.testBit i.val=true↔Q.Adj (h i) v:=by
    have H:=hmodel (e i) (Fin.last n)
    simpa [e,h,v,tcModel,i.isLt] using H
  have hv (i:Fin n):h i≠v:=by
    intro he
    have H:=congrArg Fin.val (g.injective he)
    change i.val=n at H
    omega
  unfold trGuard
  simp only [Bool.and_eq_true_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · have H:trInd n m p.val:=by
      intro i j hi hj
      by_cases he:i=j
      · subst j; simp [tcMask]
      · have hi':p.val.testBit i.val=true:=(mem_filter.mp hi).2
        have hj':p.val.testBit j.val=true:=(mem_filter.mp hj).2
        apply Bool.eq_false_iff.mpr
        intro had
        exact Q.isIndepSet_neighborSet_of_triangleFree ht v ((hLast i).mp hi').symm ((hLast j).mp hj').symm (h.injective.ne he) ((hBase i j).mp had)
    exact @decide_eq_true _ (trIndDec n m p.val) H
  · apply decide_eq_true
    constructor
    · let A:=trSet n p.val
      have hA:A.map h⊆Q.neighborFinset v:=by
        intro z hz
        obtain ⟨i,hi,rfl⟩:=mem_map.mp hz
        exact (Q.mem_neighborFinset _ _).mpr ((hLast i).mp (mem_filter.mp hi).2).symm
      have H:=card_le_card hA
      rw [card_map,card_neighborFinset_eq_degree] at H
      exact H.trans (hd v)
    · intro i
      let A:Finset (Fin n):=univ.filter fun j=>tcMask m i j=true
      have hA:A.map h⊆Q.neighborFinset (h i):=by
        intro z hz
        obtain ⟨j,hj,rfl⟩:=mem_map.mp hz
        exact (Q.mem_neighborFinset _ _).mpr ((hBase i j).mp (mem_filter.mp hj).2)
      have hEq:A.card=trDeg n m i:=rfl
      by_cases hp:p.val.testBit i.val=true
      · have hsub:insert v (A.map h)⊆Q.neighborFinset (h i):=by
          intro z hz
          rcases mem_insert.mp hz with rfl|hz
          · exact (Q.mem_neighborFinset _ _).mpr ((hLast i).mp hp)
          · exact hA hz
        have hnot:v∉A.map h:=by
          intro hmem
          obtain ⟨j,_,hj⟩:=mem_map.mp hmem
          exact hv j hj
        have H:=card_le_card hsub
        rw [card_insert_of_notMem hnot,card_map,hEq,card_neighborFinset_eq_degree] at H
        simpa [hp] using H.trans (hd _)
      · have H:=card_le_card hA
        rw [card_map,hEq,card_neighborFinset_eq_degree] at H
        simpa [hp,Bool.eq_false_of_not_eq_true hp] using H.trans (hd _)
  · apply List.all_eq_true.mpr
    intro a ha
    apply decide_eq_true
    intro he
    have hs:=trObsSound n hn m hm a ha
    let A:=trSet n a
    let B:Finset (Fin (n+1)):=insert v (A.map h)
    have hnot:v∉A.map h:=by
      intro hz
      obtain ⟨i,_,hi⟩:=mem_map.mp hz
      exact hv i hi
    have hB:B.card=5:=by rw [show B=insert v (A.map h) from rfl,card_insert_of_notMem hnot,card_map,show A.card=4 from hs.1]
    have hno (i:Fin n) (hi:i∈A):¬Q.Adj (h i) v:=by
      intro had
      have ha':a.testBit i.val=true:=(mem_filter.mp hi).2
      have hp':= (hLast i).mpr had
      have H:=congrArg (fun x:Nat=>x.testBit i.val) he
      simp [Nat.testBit_and,ha',hp'] at H
    have hI:Q.IsIndepSet (B:Set (Fin (n+1))) :=by
      intro x hx y hy hne had
      change x∈insert v (A.map h) at hx
      change y∈insert v (A.map h) at hy
      rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
      · exact hne rfl
      · obtain ⟨i,hi,rfl⟩:=mem_map.mp hy
        exact hno i hi had.symm
      · obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
        exact hno i hi had
      · obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
        obtain ⟨j,hj,rfl⟩:=mem_map.mp hy
        exact Bool.noConfusion (((hBase i j).mpr had).symm.trans (hs.2 i j hi hj))
    have H:=hα _ hI
    omega

set_option maxHeartbeats 3000000 in
theorem trCover (n:Nat) (hn:n≤7) (Q:SimpleGraph (Fin n))
    (ht:Q.CliqueFree 3)
    (hα:∀ A:Finset (Fin n),Q.IsIndepSet (A:Set (Fin n))→A.card≤4)
    (hd:∀ i,Q.degree i≤4):
    ∃ m∈trM n,∃ e:Fin n≃Fin n,∀ i j,Q.Adj i j↔tcMask m (e i) (e j)=true:=by
  classical
  induction n with
  | zero =>
    refine ⟨0,by decide,Equiv.refl _,?_⟩
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    let f:Fin n↪Fin (n+1):=Fin.castAddEmb 1
    let Q0:=Q.comap f
    obtain ⟨ht0,hα0,hd0⟩:=trInducedProps Q f ht hα hd
    obtain ⟨m,hm,e,he⟩:=ih (by omega) Q0 ht0 hα0 hd0
    let a (i:Fin n):Fin (n+1):=f (e.symm i)
    let z (_:Fin 1):Fin (n+1):=Fin.last n
    have hai:Function.Injective a:=f.injective.comp e.symm.injective
    have haz (i:Fin n) (j:Fin 1):a i≠z j:=by
      intro hh
      have H:=congrArg Fin.val hh
      change (e.symm i).val=n at H
      omega
    let g:Fin (n+1)↪Fin (n+1):=⟨Fin.append a z,Fin.append_injective_iff.mpr ⟨hai,fun i j _=>Subsingleton.elim i j,haz⟩⟩
    let p (i:Fin n):Bool:=decide (Q.Adj (a i) (Fin.last n))
    have hga (i:Fin n):g (Fin.castAdd 1 i)=a i:=by simp [g]
    have hgz (i:Fin 1):g (Fin.natAdd n i)=Fin.last n:=by simp [g,z]
    have hmodel (i j:Fin (n+1)):tcModel m p i j=true↔Q.Adj (g i) (g j):=by
      unfold tcModel
      by_cases hi:i.val<n <;> by_cases hj:j.val<n
      · simp only [dif_pos hi,dif_pos hj]
        let u:Fin n:=⟨i.val,hi⟩
        let v:Fin n:=⟨j.val,hj⟩
        have hie:i=Fin.castAdd 1 u:=Fin.ext rfl
        have hje:j=Fin.castAdd 1 v:=Fin.ext rfl
        change tcMask m u v=true↔Q.Adj (g i) (g j)
        have gu:g i=a u:=by rw [hie,hga]
        have gv:g j=a v:=by rw [hje,hga]
        rw [gu,gv]
        have H:=he (e.symm u) (e.symm v)
        rw [e.apply_symm_apply,e.apply_symm_apply] at H
        exact H.symm
      · simp only [dif_pos hi,dif_neg hj]
        let u:Fin n:=⟨i.val,hi⟩
        have hie:i=Fin.castAdd 1 u:=Fin.ext rfl
        have hje:j=Fin.natAdd n (0:Fin 1):=Fin.ext (by change j.val=n;have := j.isLt;omega)
        change p u=true↔Q.Adj (g i) (g j)
        have gu:g i=a u:=by rw [hie,hga]
        have gv:g j=Fin.last n:=by rw [hje,hgz]
        rw [gu,gv]
        change decide (Q.Adj (a u) (Fin.last n))=true↔Q.Adj (a u) (Fin.last n)
        simp only [decide_eq_true_eq]
      · simp only [dif_neg hi,dif_pos hj]
        let v:Fin n:=⟨j.val,hj⟩
        have hie:i=Fin.natAdd n (0:Fin 1):=Fin.ext (by change i.val=n;have := i.isLt;omega)
        have hje:j=Fin.castAdd 1 v:=Fin.ext rfl
        change p v=true↔Q.Adj (g i) (g j)
        have gu:g i=Fin.last n:=by rw [hie,hgz]
        have gv:g j=a v:=by rw [hje,hga]
        rw [gu,gv]
        change decide (Q.Adj (a v) (Fin.last n))=true↔Q.Adj (Fin.last n) (a v)
        simp only [decide_eq_true_eq];exact Q.adj_comm _ _
      · simp only [dif_neg hi,dif_neg hj,Bool.false_eq_true,false_iff]
        have he:i=j:=Fin.ext (by omega)
        rw [he]
        exact Q.irrefl
    obtain ⟨b0,hb0⟩:=wcTagExists n (by omega) p
    have hp:(fun i:Fin n=>b0.val.testBit i.val)=p:=funext hb0
    have hgood : trGuard n m b0.val=true:=by
      apply trGuardActual n Q g ht hα hd m (by omega) hm b0
      rw [hp];exact hmodel
    obtain ⟨b,hb,e',he'⟩:=trTransition n (by omega) m hm b0 hgood
    rw [hp] at he' 
    let G:Fin (n+1)≃Fin (n+1):=Equiv.ofBijective g (Finite.injective_iff_bijective.mp g.injective)
    refine ⟨b,hb,G.symm.trans e',?_⟩
    intro i j
    have H:=hmodel (G.symm i) (G.symm j)
    have hi:g (G.symm i)=i:=G.apply_symm_apply i
    have hj:g (G.symm j)=j:=G.apply_symm_apply j
    rw [hi,hj,he'] at H
    exact H.symm

end

section
open Finset SimpleGraph
open scoped Classical BigOperators

set_option maxHeartbeats 1800000 in
theorem trTripleLift {V:Type*} {n:Nat} [NeZero n] (P:SimpleGraph V)
    (t:Fin 3↪V) (g:Fin n↪V)
    (hdis:∀ i j,t i≠g j) (htI:∀ i j,¬P.Adj (t i) (t j)) (htg:∀ i j,¬P.Adj (t i) (g j))
    (E:Fin n→Fin n→Bool) (hmodel:∀ i j,E i j=true↔P.Adj (g i) (g j))
    (f:Fin 10↪Fin (3+n))
    (hc:∀ i j:Fin 10,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→
      (if (f i).val<3 || (f j).val<3 then false else E (Fin.ofNat n ((f i).val-3)) (Fin.ofNat n ((f j).val-3)))=false):
    ∃ f:Fin 10↪V,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j):=by
  classical
  let G:Fin (3+n)↪V:=⟨Fin.append t g,Fin.append_injective_iff.mpr ⟨t.injective,g.injective,hdis⟩⟩
  have hGleft (i:Fin 3):G (Fin.castAdd n i)=t i:=by
    change Fin.append t g (Fin.castAdd n i)=t i
    exact Fin.append_left _ _ _
  have hGright (i:Fin n):G (Fin.natAdd 3 i)=g i:=by
    change Fin.append t g (Fin.natAdd 3 i)=g i
    exact Fin.append_right _ _ _
  have H (i j:Fin (3+n)) (had:P.Adj (G i) (G j)):
      (if i.val<3 || j.val<3 then false else E (Fin.ofNat n (i.val-3)) (Fin.ofNat n (j.val-3)))=true:=by
    by_cases hi:i.val<3 <;> by_cases hj:j.val<3
    · let a:Fin 3:=⟨i.val,hi⟩
      let b:Fin 3:=⟨j.val,hj⟩
      have hie:i=Fin.castAdd n a:=Fin.ext rfl
      have hje:j=Fin.castAdd n b:=Fin.ext rfl
      exact (htI a b (by simpa only [hie,hje,hGleft] using had)).elim
    · let a:Fin 3:=⟨i.val,hi⟩
      let b:Fin n:=⟨j.val-3,by omega⟩
      have hie:i=Fin.castAdd n a:=Fin.ext rfl
      have hje:j=Fin.natAdd 3 b:=Fin.ext (by dsimp [b];omega)
      exact (htg a b (by simpa only [hie,hje,hGleft,hGright] using had)).elim
    · let a:Fin n:=⟨i.val-3,by omega⟩
      let b:Fin 3:=⟨j.val,hj⟩
      have hie:i=Fin.natAdd 3 a:=Fin.ext (by dsimp [a];omega)
      have hje:j=Fin.castAdd n b:=Fin.ext rfl
      exact (htg b a (by simpa only [hie,hje,hGleft,hGright] using had.symm)).elim
    · simp only [decide_eq_false hi,decide_eq_false hj,Bool.false_or,if_false]
      let a:Fin n:=⟨i.val-3,by omega⟩
      let b:Fin n:=⟨j.val-3,by omega⟩
      have hie:i=Fin.natAdd 3 a:=Fin.ext (by dsimp [a];omega)
      have hje:j=Fin.natAdd 3 b:=Fin.ext (by dsimp [b];omega)
      have h1:Fin.ofNat n (i.val-3)=a:=Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h2:Fin.ofNat n (j.val-3)=b:=Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h1,h2]
      exact (hmodel a b).mpr (by simpa only [hie,hje,hGright] using had)
  refine ⟨f.trans G,?_⟩
  intro i j hij hh had
  exact Bool.noConfusion ((H _ _ had).symm.trans (hc i j hij hh))

set_option maxHeartbeats 2500000 in
theorem trEightActual {V:Type*} (P:SimpleGraph V) (ht:P.CliqueFree 3)
    (t:Fin 3↪V) (g:Fin 8↪V) (hdis:∀ i j,t i≠g j)
    (htI:∀ i j,¬P.Adj (t i) (t j)) (htg:∀ i j,¬P.Adj (t i) (g j))
    (hα:∀ A:Finset (Fin 8),(∀ i∈A,∀ j∈A,¬P.Adj (g i) (g j))→A.card≤4):
    (∃ f:Fin 10↪V,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬P.Adj (f i) (f j)) ∨
    (∃ k:Fin 14,∃ e:Fin 8≃Fin 8,∀ i j:Fin 8,P.Adj (g i) (g j)↔tcMask (txBase k) (e i) (e j)=true):=by
  classical
  let Q:=P.comap g
  have hQt:Q.CliqueFree 3:=SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap (G:=P) g).isContained ht
  have hQα (A:Finset (Fin 8)) (hA:Q.IsIndepSet (A:Set (Fin 8))):A.card≤4:=by
    apply hα A
    intro i hi j hj had
    by_cases he:i=j
    · subst j;exact P.irrefl had
    · exact hA hi hj he had
  have hQd (i:Fin 8):Q.degree i≤4:=by
    rw [←card_neighborFinset_eq_degree]
    apply hQα
    simpa using Q.isIndepSet_neighborSet_of_triangleFree hQt i
  let f:Fin 7↪Fin 8:=Fin.castAddEmb 1
  let Q0:=Q.comap f
  obtain ⟨ht0,hα0,hd0⟩:=trInducedProps Q f hQt hQα hQd
  obtain ⟨m,hm,e,he⟩:=trCover 7 (by decide) Q0 ht0 hα0 hd0
  let a (i:Fin 7):Fin 8:=f (e.symm i)
  have hai:Function.Injective a:=f.injective.comp e.symm.injective
  let s:Fin 7↪Fin 8:=⟨a,hai⟩
  have hm7 (i j:Fin 7):tcMask m i j=true↔P.Adj (g (s i)) (g (s j)):=by
    have H:=he (e.symm i) (e.symm j)
    rw [e.apply_symm_apply,e.apply_symm_apply] at H
    exact H.symm
  rcases trFinal7Sound m hm with hbad|⟨c,hci,hc⟩
  · let z (_:Fin 1):Fin 8:=Fin.last 7
    have haz (i:Fin 7) (j:Fin 1):s i≠z j:=by
      intro hh
      have H:=congrArg Fin.val hh
      change (e.symm i).val=7 at H
      omega
    let G:Fin 8↪Fin 8:=⟨Fin.append s z,Fin.append_injective_iff.mpr ⟨s.injective,fun i j _=>Subsingleton.elim i j,haz⟩⟩
    have hga (i:Fin 7):G (Fin.castAdd 1 i)=s i:=by
      change Fin.append s z (Fin.castAdd 1 i)=s i
      exact Fin.append_left _ _ _
    have hgz:G 7=Fin.last 7:=by
      change Fin.append s z (Fin.natAdd 7 (0:Fin 1))=z 0
      exact Fin.append_right _ _ _
    obtain ⟨p,hp⟩:=wcTagExists 7 (by decide) (fun i=>decide (Q.Adj (s i) (Fin.last 7)))
    have hmodel (i j:Fin 8):tcModel m (fun i:Fin 7=>p.val.testBit i.val) i j=true↔Q.Adj (G i) (G j):=by
      unfold tcModel
      by_cases hi:i.val<7 <;> by_cases hj:j.val<7
      · simp only [dif_pos hi,dif_pos hj]
        let u:Fin 7:=⟨i.val,hi⟩
        let v:Fin 7:=⟨j.val,hj⟩
        have hie:i=Fin.castAdd 1 u:=Fin.ext rfl
        have hje:j=Fin.castAdd 1 v:=Fin.ext rfl
        change tcMask m u v=true↔Q.Adj (G i) (G j)
        rw [hie,hje,hga,hga]
        exact hm7 u v
      · simp only [dif_pos hi,dif_neg hj]
        let u:Fin 7:=⟨i.val,hi⟩
        have hie:i=Fin.castAdd 1 u:=Fin.ext rfl
        have hje:j=7:=Fin.ext (by omega)
        change p.val.testBit u.val=true↔Q.Adj (G i) (G j)
        rw [hie,hje,hga,hgz,hp]
        exact ⟨of_decide_eq_true,decide_eq_true⟩
      · simp only [dif_neg hi,dif_pos hj]
        let u:Fin 7:=⟨j.val,hj⟩
        have hie:i=7:=Fin.ext (by omega)
        have hje:j=Fin.castAdd 1 u:=Fin.ext rfl
        change p.val.testBit u.val=true↔Q.Adj (G i) (G j)
        rw [hie,hje,hga,hgz,hp]
        exact ⟨fun h=>(of_decide_eq_true h).symm,fun h=>decide_eq_true h.symm⟩
      · simp only [dif_neg hi,dif_neg hj,Bool.false_eq_true,false_iff]
        have he:i=j:=Fin.ext (by omega)
        rw [he];exact Q.irrefl
    have hguard:trGuard 7 m p.val=true:=trGuardActual 7 Q G hQt hQα hQd m (by decide) hm p hmodel
    rcases trFinal8 m hbad p hguard with ⟨c,hci,hc⟩|⟨k,e',he'⟩
    · left
      exact trTripleLift P t (G.trans g) (fun i j=>hdis i (G j)) htI (fun i j=>htg i (G j))
        (tcModel m (fun i:Fin 7=>p.val.testBit i.val)) hmodel ⟨trMap8 c,hci⟩ hc
    · right
      let G':Fin 8≃Fin 8:=Equiv.ofBijective G (Finite.injective_iff_bijective.mp G.injective)
      refine ⟨k,G'.symm.trans e',?_⟩
      intro i j
      have H:=hmodel (G'.symm i) (G'.symm j)
      have hi:G (G'.symm i)=i:=G'.apply_symm_apply i
      have hj:G (G'.symm j)=j:=G'.apply_symm_apply j
      rw [hi,hj,he'] at H
      exact H.symm
  · left
    exact trTripleLift P t (s.trans g) (fun i j=>hdis i (s j)) htI (fun i j=>htg i (s j))
      (tcMask m) hm7 ⟨trMap7 c,hci⟩ hc

end

section
open Finset SimpleGraph
open scoped Classical BigOperators
set_option maxHeartbeats 1500000 in
theorem trSmallD (d:Nat) (hd:d≤6)
    (Q:SimpleGraph (Fin 3⊕(Fin d⊕Fin (15-d)))) (ht:Q.CliqueFree 3)
    (hTT:∀ i j:Fin 3,¬Q.Adj (Sum.inl i) (Sum.inl j))
    (hTX:∀ i:Fin 3,∀ j:Fin (15-d),¬Q.Adj (Sum.inl i) (Sum.inr (Sum.inr j)))
    (hα:∀ A:Finset (Fin (15-d)),
      (∀ i∈A,∀ j∈A,¬Q.Adj (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)))→A.card≤4):
    ∃ f:Fin 10↪(Fin 3⊕(Fin d⊕Fin (15-d))),∀ i j,i<j→
      (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬Q.Adj (f i) (f j):=by
  classical
  let r:Fin 8↪Fin (15-d):=⟨Fin.castLE (by omega),fun i j h=>Fin.ext (congrArg (fun x:Fin (15-d)=>x.val) h)⟩
  let t:Fin 3↪(Fin 3⊕(Fin d⊕Fin (15-d))):=⟨Sum.inl,Sum.inl_injective⟩
  let g:Fin 8↪(Fin 3⊕(Fin d⊕Fin (15-d))):=
    ⟨fun i=>Sum.inr (Sum.inr (r i)),Sum.inr_injective.comp (Sum.inr_injective.comp r.injective)⟩
  have hdis (i:Fin 3) (j:Fin 8):t i≠g j:=by
    intro h
    change Sum.inl i = (Sum.inr (Sum.inr (r j)) : Fin 3 ⊕ (Fin d ⊕ Fin (15-d))) at h
    cases h
  have hα' (A:Finset (Fin 8)) (hA:∀ i∈A,∀ j∈A,¬Q.Adj (g i) (g j)):A.card≤4:=by
    have HI:∀ i∈A.map r,∀ j∈A.map r,¬Q.Adj (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)):=by
      intro i hi j hj
      obtain ⟨a,ha,rfl⟩:=mem_map.mp hi
      obtain ⟨b,hb,rfl⟩:=mem_map.mp hj
      exact hA a ha b hb
    have H:=hα (A.map r) HI
    simpa using H
  rcases trEightActual Q ht t g hdis hTT (fun i j=>hTX i (r j)) hα' with h|⟨k,e,he⟩
  · exact h
  · apply txRegisteredExtension d hd Q ht hTT hTX hα k (e.symm.toEmbedding.trans r)
    intro i j
    have H:=he (e.symm i) (e.symm j)
    rw [e.apply_symm_apply,e.apply_symm_apply] at H
    exact H

end

section
open Finset SimpleGraph
open scoped BigOperators
def tzTypesTable : List (List Nat):=[[7, 14, 21, 42, 81, 168, 208, 224], [15, 28, 56, 66, 129, 240], [15, 28, 56, 66, 240], [15, 28, 56, 240], [15, 28, 35, 240], [15, 28, 35, 208, 224], [15, 28, 34, 65, 240], [15, 28, 34, 240], [15, 28, 240], [15, 24, 36, 66, 129, 240], [15, 24, 36, 66, 240], [15, 24, 36, 240], [15, 24, 240], [15, 240]]
def tzIndTable : List (List Nat):=[[1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 17, 20, 21, 32, 34, 40, 42, 64, 65, 80, 81, 96, 128, 136, 144, 160, 168, 192, 208, 224], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24, 28, 32, 40, 48, 56, 64, 66, 80, 96, 112, 128, 129, 144, 160, 176, 192, 208, 224, 240], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24, 28, 32, 40, 48, 56, 64, 66, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24, 28, 32, 40, 48, 56, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24, 28, 32, 33, 34, 35, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24, 28, 32, 33, 34, 35, 64, 80, 96, 128, 144, 160, 192, 208, 224], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24, 28, 32, 34, 48, 64, 65, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24, 28, 32, 34, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24, 28, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24, 32, 36, 48, 64, 66, 80, 96, 112, 128, 129, 144, 160, 176, 192, 208, 224, 240], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24, 32, 36, 48, 64, 66, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24, 32, 36, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240]]

def tzTypes (k:Fin 14):List Nat:=tzTypesTable[k.val]?.getD []
def tzInds (k:Fin 14):List Nat:=tzIndTable[k.val]?.getD []
def tzTypeProp (k:Fin 14) (p:Nat):Prop:=
    0<(trSet 8 p).card ∧ (trSet 8 p).card≤4 ∧ trInd 8 (txBase k) p ∧
    ∀ i:Fin 8,i∉trSet 8 p→∃ j∈trSet 8 p,tcMask (txBase k) i j=true
def tzTypeDec (k:Fin 14) (p:Nat):Decidable (tzTypeProp k p):=by unfold tzTypeProp trInd;infer_instance
def tzTypeB (k:Fin 14) (p:Nat):Bool:=@decide _ (tzTypeDec k p)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem tzIndAll : ∀ k:Fin 14,(tzInds k).all (fun a=>@decide _ (trIndDec 8 (txBase k) a))=true:=by decide
theorem tzIndSound (k:Fin 14) (a:Nat) (ha:a∈tzInds k):trInd 8 (txBase k) a:=
  @of_decide_eq_true _ (trIndDec 8 (txBase k) a) (List.all_eq_true.mp (tzIndAll k) a ha)

def tzGen (k:Fin 14):Nat→Nat→List (List Nat)
  | 0,_=>[[]]
  | n+1,lo=>((tzTypes k).filter fun a=>decide (lo≤a)).flatMap
       fun a=>(tzGen k n a).map (a::·)
theorem tzGenComplete (k:Fin 14) (L:List Nat) (lo:Nat) (hs:L.Pairwise (·≤·))
    (hlo:∀ a∈L,lo≤a) (hm:∀ a∈L,a∈tzTypes k):
    L∈tzGen k L.length lo:=by
  induction L generalizing lo with
  | nil=>simp [tzGen]
  | cons a L ih=>
    have hh:=List.pairwise_cons.mp hs
    have hL:=ih a hh.2 hh.1 (fun b hb=>hm b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons,tzGen,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,List.mem_map]
    exact ⟨a,⟨hm a (by simp),hlo a (by simp)⟩,L,hL,rfl⟩
def tzCap (k:Fin 14) (L:List Nat):Bool:= (List.finRange 8).all (fun i=>
  let c:Nat:=(L.filter fun a=>a.testBit i.val).length
  decide (1≤c ∧ c+trDeg 8 (txBase k) i≤7))
def tzAlpha (k:Fin 14) (L:List Nat):Bool:=(tzInds k).all (fun a=>
  decide ((trSet 8 a).card+(L.filter fun p=>decide (a &&& p=0)).length≤7))
def tzMaxR (k:Fin 14) (L:List Nat):Bool:=decide
  (∀ i j:Fin 8,i<j→tcMask (txBase k) i j=false→
    (∃ h:Fin 8,tcMask (txBase k) i h=true ∧ tcMask (txBase k) j h=true) ∨
      ∃ p∈L,p.testBit i.val=true ∧ p.testBit j.val=true)
def tzValid (k:Fin 14) (L:List Nat):Bool:=tzCap k L && tzAlpha k L && tzMaxR k L
def tzEdge (k:Fin 14) (L:List Nat) (i j:Fin 18):Bool:=
  let a:=min i.val j.val
  let b:=max i.val j.val
  if a<3 then decide (3≤b ∧ b<10)
  else if a<10 then (if b<10 then false else (L[a-3]?.getD 0).testBit (b-10))
  else tcMask (txBase k) (Fin.ofNat 8 (a-10) : Fin 8) (Fin.ofNat 8 (b-10) : Fin 8)
def tzMap (c:Nat) (i:Fin 10):Fin 18:=Fin.ofNat 18 (c/18^i.val)
def tzGood (k:Fin 14) (L:List Nat) (c:Nat):Prop:=
  Function.Injective (tzMap c)∧∀ i j:Fin 10,i<j→
    (618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→tzEdge k L (tzMap c i) (tzMap c j)=false
def tzGoodDec (k:Fin 14) (L:List Nat) (c:Nat):Decidable (tzGood k L c):=by unfold tzGood Function.Injective;infer_instance
def tzKey (L:List Nat):Nat:=L.foldr (fun a b=>a+256*b) 0
def tzCert (R:List (Nat×Nat)) (L:List Nat):Nat:=((R.find? fun r=>r.1==tzKey L).getD (0,0)).2
def tzCell (k:Fin 14) (a b:Nat) (R:List (Nat×Nat)):Prop:=
    (tzGen k 5 b).all (fun L=> !(tzValid k (a::b::L)) ||
      @decide _ (tzGoodDec k (a::b::L) (tzCert R (a::b::L))))=true
theorem tzCellSound (k:Fin 14) (a b:Nat) (R:List (Nat×Nat)) (h:tzCell k a b R)
    (L:List Nat) (hL:L∈tzGen k 5 b) (hv:tzValid k (a::b::L)=true):
    ∃ c,tzGood k (a::b::L) c:=by
  have H:=List.all_eq_true.mp h L hL
  simp [hv] at H
  exact ⟨_,H⟩

end

section
open Finset SimpleGraph
open scoped BigOperators

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem tzTypeCell0:∀ p:Fin 256,tzTypeB 0 p.val=true→p.val∈tzTypes 0:=by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_0_0:tzCell 0 7 7 [(63279814874171143,830356949768),(58731861236975367,830358216608),(63235460864345863,830970372685),(63279441329456903,832192976084),(63297033515501319,829787571284),(58776215364241159,830358315752),(63279814991611655,831582592699),(63279986790303495,832192976084),(63297578976347911,829787571284),(58731693850691335,832193028121),(63235293478061831,830358350925),(63279273943172871,832192876940),(63296866129217287,830358350925),(58732235016570631,832193028121),(63235834643941127,830358350925),(63279815109052167,832192876940),(63297407295096583,830358350925),(58731861706737415,832192923163),(63235461334107911,830970570939),(63279441799218951,832192976084),(63297033985263367,830970570939),(58776215834003207,832191033613),(63279815461373703,831582685995),(63279987260065543,832192976084),(63297579446109959,830970570939),(58732236023203591,832193028121),(63235835650574087,830358350925),(63279816115685127,832192876940),(63297408301729543,830358350925),(58776217947932423,832191033613),(63279817575302919,831582685995),(63279989373994759,832192976084),(63297581560039175,830970570939),(58731861237434119,832532999359),(63235460864804615,830505602732),(63279441329915655,830505690248),(63297033515960071,830505602732),(58776215364699911,832531115623),(63279814992070407,830505701876),(63279986790762247,830505690248),(63297578976806663,830505602732),(47377037271107335,831990791839),(58636036339533575,831378670646),(63139635966904071,829893481862),(58731693851150087,830507321587),(63235293478520583,831121531910),(58775674316261127,830694353989),(63279273943631623,829893481862),(63296866129676039,832202324690),(47472862286448391,830439297481),(58731861354874631,830696243233),(63235460982245127,829893382718),(63279441447356167,831121421444),(63297033633400583,832202435462),(58732235017029383,830507321587),(63235834644399879,830356373913),(58776215482140423,830694353989),(63279815109510919,829893481862),(63297407295555335,832202324690),(63279986908202759,829778159950),(63297579094247175,832202435462),(63297647813723911,832202330504),(47377205127153415,831990692695),(58636204195579655,830766450632),(63139803822950151,829893476048),(58731861707196167,831122427590),(63235461334566663,830509416854),(58775842172307207,832529121115),(63279441799677703,829893476048),(63297033985722119,832202423834),(58776215834461959,832203264283),(63279815461832455,830368613150),(58776387633153799,832529121115),(63279987260524295,829893476048),(63297579446568711,832202423834),(47472863293081351,831020408414),(58731862361507591,832532894401),(63235461988878087,829893382718),(63279442453989127,831121421444),(63297034640033543,832202435462),(58732236023662343,830510219221),(63235835651032839,829789717317),(58776216488773383,832531010665),(63279816116143879,829893481862),(63297408302188295,832202324690),(63279987914835719,834675917615),(63297580100880135,832202435462),(63297648820356871,832202330504),(58776217948391175,832203270114),(63279817575761671,835252137683),(58776389747083015,832529121115),(63279989374453511,829893476048),(63297581560497927,832202423834),(63279990045542151,831848031297),(63297582231586567,832202435462),(63297650951063303,832202330504),(58731693851608839,830507321587),(63235293478979335,830507580139),(63279273944090375,830507492623),(63296866130134791,830507492623),(58732235017488135,830507321587),(63235834644858631,830507580139),(63279815109969671,830507492623),(63297407296014087,830507492623),(47377037623887623,831990786025),(58636036692313863,831378676460),(63139636319684359,829895272609),(58731694203930375,829895416141),(63235293831300871,831121426952),(58775674669041415,832191034261),(63279274296411911,829895272609),(63296866482456327,832204325353),(47472862639228679,829827496993),(58731861707654919,832192923811),(63235461335025415,829895371753),(63279441800136455,831121526402),(63297033986180871,832204214581),(58732235369809671,829895416141),(63235834997180167,835288143479),(58776215834920711,832191034261),(63279815462291207,829895272609),(63297407648335623,832204325353),(63279987260983047,834641905715),(63297579447027463,832204214581),(63297648166504199,832204220395),(47473236955694855,829793484787),(58732236024121095,832193028769),(63235835651491591,829895365939),(63279816116602631,830366618929),(63297408302647047,832204313725),(58732237483738887,829895416141),(63235837111109383,831882148497),(58776217948849927,832191034261),(63279817576220423,829895272609),(63297409762264839,832204325353),(63279989374912263,834641905715),(63297581560956679,832204214581),(63297650280433415,832204220395),(47377205128988423,831990692695),(58636204197414663,830766450632),(63139803824785159,831990692695),(58731861709031175,832257064489),(63235461336401671,830509416854),(58775842174142215,832274857913),(63279441801512711,831121497247),(63297033987557127,831121497247),(58776215836296967,830372182334),(63279815463667463,830368613150),(58776387634988807,1668017228745),(63279987262359303,1250483167929),(63297579448403719,830358374254),(47472863294916359,832208833842),(58731862363342599,831121480214),(63235461990713095,832272128545),(63279442455824135,831121421444),(63297034641868551,829897161854),(58732236025497351,831596607963),(63235835652867847,835254131579),(58776216490608391,832240839859),(63279816117978887,832238127967),(63297408304023303,832238127967),(63279987916670727,834675917615),(63297580102715143,832202331152),(63297648822191879,832238127967),(58776217950226183,830984405408),(63279817577596679,835252137683),(58776389748918023,1460440623837),(63279989376288519,1250483167929),(63297581562332935,835250562701),(63279990047377159,1460440623837),(63297582233421575,1646589528615),(63297650952898311,835256131918),(47473236959627015,1668017333397),(58732236028053255,830370182605),(63235835655423751,1250483272581),(63279816120534791,830366618929),(63297408306579207,830358373929),(58732237487671047,1460440728795),(63235837115041543,1460440728795),(58776217952782087,832206839298),(63279817580152583,1646589633267),(63297409766196999,1646589633267),(63279989378844423,834641905715),(63297581564888839,834640226081),(63297650284365575,834643911885)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_0_1:tzCell 0 7 14 [(58731861237435911,830471425952),(63235460864806407,830356583829),(63279441329917447,830356374236),(63297033515961863,830358368421),(58776215364701703,830437413746),(63279814992072199,830354694279),(63279986790764039,830356374236),(63297578976808455,830358368421),(47377037271109127,830118140384),(58636036339535367,829825298690),(63139635966905863,830964920108),(58731693851151879,830120024120),(63235293478522375,830356373913),(58775674316262919,829825298690),(63279273943633415,830964920108),(63296866129677831,829789501875),(47472862286450183,830116251140),(58731861354876423,829859310896),(63235460982246919,831577035164),(63279441447357959,830370601845),(63297033633402375,830358368421),(58732235017031175,830120024120),(63235834644401671,830356373913),(58776215482142215,829825298690),(63279815109512711,830964920108),(63297407295557127,829789501875),(63279986908204551,830356380070),(63297579094248967,830358368421),(63297647813725703,829789711485),(47377205127155207,832193034278),(58636204195581447,829791601052),(63139803822951943,830356374236),(58731861707197959,831582703814),(63235461334568455,829823414955),(58775842172308999,829791601052),(63279441799679495,830356374236),(63297033985723911,829823414955),(58776215834463751,830970588758),(63279815461834247,830368613150),(58776387633155591,829791601052),(63279987260526087,830356374236),(63297579446570503,830358374254),(47472863293083143,832191039770),(58731862361509383,829859625158),(63235461988879879,831578819756),(63279442453990919,835864363852),(63297034640035335,830970594267),(58732236023664135,831582598856),(63235835651034631,829789717317),(58776216488775175,829825613258),(63279816116145671,830968489292),(63297408302190087,829789717317),(63279987914837511,835862684218),(63297580100881927,830358374253),(63297648820358663,829789717317),(58776217948392967,830970588758),(63279817575763463,835252137683),(58776389747084807,829791601052),(63279989374455303,830356374236),(63297581560499719,835250562701),(63279990045543943,835866358360),(63297582231588359,2019867864424),(63297650951065095,835256131918),(47377037271567879,832567011260),(58636036339994119,837154827986),(63139635967364615,831990791841),(58731693851610631,831956680796),(63235293478981127,830732438733),(58775674316721671,830442308354),(63279273944092167,830442308354),(63296866130136583,830442308354),(47472862286908935,832565127524),(58731861355335175,830476308915),(63235460982705671,830476320577),(63279441447816711,830370601845),(63297033633861127,830374176860),(58732235017489927,831956680796),(63235834644860423,830732438733),(58776215482600967,830442308354),(63279815109971463,830442308354),(63297407296015879,830442308354),(63279986908663303,830356380070),(63297579094707719,1028691092428),(63297647814184455,1028691302038),(47377037623889415,832566906302),(58636036692315655,831378677108),(63139636319686151,831990786027),(58731694203932167,831956575838),(63235293831302663,835319274831),(58775674669043207,831020513408),(63279274296413703,831020513408),(63296866482458119,831268890548),(47377205127613959,831990692697),(58636204196040199,837119241104),(63139803823410695,831990692697),(47472862639230471,832565022566),(58731861707656711,830476306161),(63235461335027207,830367822769),(58775842172767751,830080501180),(63279441800138247,829792394037),(63297033986182663,829780166446),(58732235369811463,831956575838),(63235834997181959,835288143479),(58776215834922503,830442305600),(63279815462292999,830368613150),(63297407648337415,830656813589),(58776387633614343,830080710790),(63279987260984839,830356380070),(63297579447029255,829780166446),(63297648166505991,830657029030),(47472863293541895,832205264658),(58731862361968135,835864363546),(63235461989338631,830986393797),(63279442454449671,835864363852),(63297034640494087,830986399628),(47473236955696647,832563133016),(58732236024122887,831593038779),(63235835651493383,831593056272),(58776216489233927,835862788564),(63279816116604423,1028691897073),(63297408302648839,1027527236457),(63279987915296263,835862684218),(63297580101340679,1028980196333),(63297648820817415,1028980417605),(58732237483740679,831956575838),(63235837111111175,831882148497),(58776217948851719,830980836224),(63279817576222215,830980836224),(63297409762266631,831269940128),(58776389747543559,835868346119),(63279989374914055,1029916339872),(63297581560958471,1239868012973),(63297650280435207,1239868018787),(63279990046002695,835866358360),(63297582232047111,1029593223728),(63297650951523847,2625926126327),(63297651219959303,2625931701375),(47377205128990215,831990692697),(58636204197416455,830766451280),(63139803824786951,831990692697),(58731861709032967,830475154989),(63235461336403463,830367822769),(58775842174144007,830440524086),(63279441801514503,830440518255),(63297033987558919,830358374254),(58776215836298759,830372182334),(63279815463669255,830368613150),(58776387634990599,2020504765820),(63279987262361095,2020504754158),(63297579448405511,830358374254),(47377205783301639,831990587739),(58636204851727879,837090792590),(63139804479098375,831990587739),(47472863294918151,832208833842),(58731862363344391,831578820404),(63235461990714887,831578808742),(58775842828455431,831304057004),(63279442455825927,830982824613),(63297034641870343,830982830444),(58732236025499143,831596607963),(63235835652869639,835254131579),(58776216490610183,1228887826963),(63279816117980679,1040284286250),(63297408304025095,835252457776),(58776388289302023,1228887844439),(63279987916672519,1228275630239),(63297580102716935,1041508722606),(63297648822193671,835256131918),(58776217950227975,830984405408),(63279817577598471,835252137683),(58776389748919815,2020504765820),(63279989376290311,2020504754158),(63297581562334727,835250562701),(58776390420008455,2019867876086),(63279990047378951,2019867864424),(63297582233423367,2019867864424),(63297650952900103,835256131918),(47472863297474055,1029379698458),(58731862365900295,1030617340550),(63235461993270791,1029379698458),(47473236959628807,1438408691861),(58732236028055047,1028869509265),(63235835655425543,1437830484053),(58776216493166087,1028691897073),(63279816120536583,1028691897073),(63297408306580999,1027527236457),(58732237487672839,1239403186733),(63235837115043335,1240032382097),(58776217952783879,1030528548258),(63279817580154375,1238643576617),(63297409766198791,1238643582125),(58776389751475719,1030528554072),(63279989378846215,1029916339872),(63297581564890631,1239868012973),(63297650284367367,1239868018787)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_0_2:tzCell 0 7 21 [(58731693851612423,830507321587),(63235293478982919,830356368727),(63279273944093959,830356577674),(63296866130138375,830358368097),(58732235017491719,830507321587),(63235834644862215,830356368727),(63279815109973255,830356577674),(63297407296017671,830358368097),(47377037623891207,829861508893),(58636036692317447,832191034261),(63139636319687943,831578814247),(58731694203933959,829895416141),(63235293831304455,836476583883),(58775674669044999,832191034261),(63279274296415495,831578814247),(63296866482459911,830970593944),(47472862639232263,829827496993),(58731861707658503,832192923811),(63235461335028999,830968483783),(63279441800140039,830978152908),(63297033986184455,830970593943),(58732235369813255,829895416141),(63235834997183751,836474904249),(58776215834924295,832191034261),(63279815462294791,831578814247),(63297407648339207,830358373930),(63279987260986631,834641905715),(63297579447031047,834640237743),(63297648166507783,834643911885),(47473236955698439,829793484787),(58732236024124679,832193028769),(63235835651495175,830356368727),(63279816116606215,830366618929),(63297408302650631,830358373929),(58732237483742471,829895416141),(63235837111112967,836478578391),(58776217948853511,832191034261),(63279817576224007,831578814247),(63297409762268423,2218227148959),(63279989374915847,834641905715),(63297581560960263,834640226081),(63297650280436999,834643911885),(47377037625267463,837190828867),(58636036693693703,831990841735),(63139636321064199,831990830073),(58731694205310215,1030005225513),(58775674670421255,1029379803452),(63279274297791751,1029379803452),(47377205128992007,831644844475),(58636204197418247,831990792299),(63139803824788743,831990830073),(47472862640608519,830729627990),(58731861709034759,832257064489),(63235461336405255,830440518255),(58775842174145799,832274857913),(63279441801516295,831644832813),(63297033987560711,830440524086),(58732235371189511,1028693885463),(58776215836300551,1028801595644),(63279815463671047,1028693891294),(58776387634992391,1438406697335),(63279987262362887,1437828489527),(63297579448407303,1027527236782),(47472863294919943,830982830444),(58731862363346183,831121480214),(63235461990716679,830982824613),(63279442455827719,831012165131),(63297034641872135,831004606149),(47473236957074695,1030530548616),(58732236025500935,1029918316923),(63235835652871431,1029918334416),(58776216490611975,832240839859),(63279816117982471,1239257575391),(63297408304026887,1239869797241),(63279987916674311,834675917615),(63297580102718727,834674249643),(63297648822195463,834677923785),(58732237485118727,1029918322737),(58776217950229767,1029306114368),(63279817577600263,1029306114368),(58776389748921607,1438406697335),(63279989376292103,1437616859927),(63297581562336519,1438229081777),(63279990047380743,1240032276815),(63297582233425159,1238645366699),(63297650952901895,1239869803055),(47473236959630599,2218864050355),(58732236028056839,830370182605),(63235835655427335,2218864038693),(63279816120538375,830366618929),(63297408306582791,830358373929),(47473238419248391,2218227160621),(58732237487674631,2220700605133),(63235837115045127,2218227148959),(58776217952785671,832206839298),(63279817580156167,2220088478415),(63297409766200583,2218227148959),(63279989378848007,834641905715),(63297581564892423,834640226081),(63297650284369159,834643911885)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_0_3:tzCell 0 7 42 [(47377205128997383,830766154291),(58636204197423623,830356374884),(63139803824794119,830766186574),(58731861709040135,830475154989),(58775842174151175,1043444913224),(63279441801521671,2418587144149),(47377205783308807,830154292790),(58636204851735047,837090792590),(63139804479105543,830154281128),(47472863294925319,832208833842),(58731862363351559,831578820404),(63235461990722055,831578808742),(58775842828462599,1228993432816),(63279442455833095,1228361419005),(63297034641877511,2419163355001),(58732236025506311,831596607963),(58776216490617351,1043478925430),(63279816117987847,2418589027885),(58776388289309191,1460426821625),(63279987916679687,2416754455358),(63297580102724103,2419163355001),(47472863297481223,1638620855200),(58731862365907463,1029480764750),(63235461993277959,2418589120892),(47473236959635975,1438388900848),(58732236028062215,1440231331744),(63235835655432711,2417366681509),(58776216493173255,1030600124395),(63279816120543751,2417978790428),(63297408306588167,2419167127981),(58732237487680007,1239395134917),(58776217952791047,1241838215780),(63279817580161543,2418589127029),(58776389751482887,1449420297663),(63279989378853383,2417366675372),(63297581564897799,2419165244245)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_0_4:tzCell 0 7 81 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_0_5:tzCell 0 7 168 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_0_6:tzCell 0 7 208 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_0_7:tzCell 0 7 224 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_1_1:tzCell 0 14 14 [(63279441329917454,830356337408),(58636036339535374,830970553766),(63139635966905870,832192917652),(58775674316262926,830970553766),(63279273943633422,831582645243),(58731861354876430,831582668822),(63235460982246926,832191028102),(63279441447357966,832192999286),(63297033633402382,832191028102),(58776215482142222,830970553766),(63279815109512718,831582645243),(63279986908204558,832192999286),(63297579094248974,830970530187),(58636204195581454,830358333752),(63139803822951950,832193022610),(58775842172309006,830358333752),(63279441799679502,831582546099),(58731862361509390,831582668822),(63235461988879886,832191028102),(63279442453990926,832192999286),(63297034640035342,832191028102),(58776216488775182,830970553766),(63279816116145678,831582645243),(63279987914837518,832192999286),(63297580100881934,830970530187),(47377037271567886,832257058330),(58636036339994126,830507532146),(63139635967364622,832257058330),(58731693851610638,831956800352),(63235293478981134,831956779697),(58775674316721678,831119608000),(63279273944092174,832257035006),(63296866130136590,832272653093),(47472862286908942,832291070536),(58731861355335182,830507637121),(63235460982705678,832291070536),(63279441447816718,830370601845),(63297033633861134,830374176860),(58732235017489934,831956800352),(63235834644860430,831956779697),(58776215482600974,831119608000),(63279815109971470,832257035006),(63297407296015886,832272653093),(63279986908663310,830356380070),(63297579094707726,1251029358399),(63297647814184462,1668001417879),(58636036692315662,831002385520),(63139636319686158,831119590268),(58775674669043214,831004599344),(63279274296413710,831006595229),(47377205127613966,830509519888),(58636204196040206,837119241104),(63139803823410702,830509519888),(58731861707656718,831612715984),(63235461335027214,831731810299),(58775842172767758,832240017208),(63279441800138254,832224935998),(63297033986182670,832238635039),(58776215834922510,831004599344),(63279815462293006,831006595229),(58776387633614350,832841257856),(63279987260984846,832841257856),(63297579447029262,832841246194),(47472863293541902,832205264658),(58731862361968142,835864363546),(63235461989338638,830986393797),(63279442454449678,835864363852),(63297034640494094,830986399628),(58732236024122894,832308035806),(63235835651493390,831731915274),(58776216489233934,832274029414),(63279816116604430,831661815214),(63297408302648846,832272647262),(63279987915296270,835862684218),(63297580101340686,1251029358399),(63297648820817422,1460442618399),(58776217948851726,831004599344),(63279817576222222,831006595229),(58776389747543566,832841257856),(63279989374914062,832841257856),(63297581560958478,832841246194),(63279990046002702,835866358360),(63297582232047118,1251029358399),(63297650951523854,1460495251722),(58636204197416462,830356363216),(63139803824786958,830367978091),(58775842174144014,830358367124),(63279441801514510,830360839723),(47377205783301646,829897299874),(58636204851727886,837090792590),(63139804479098382,829897299874),(58731862363344398,831578808736),(63235461990714894,831592412322),(58775842828455438,832206215242),(63279442455825934,832191028750),(63297034641870350,832204634478),(58776216490610190,830970587138),(63279816117980686,830973059754),(58776388289302030,832807245956),(63279987916672526,832807234294),(63297580102716942,832807234294),(47472863297474062,1251027468183),(58731862365900302,1251027466653),(63235461993270798,1251027466653),(58732236028055054,1250483272581),(63235835655425550,831660430937),(58776216493166094,1251061478553),(63279816120536590,1251061478553),(63297408306581006,832272653093),(58776217952783886,831004599344),(63279817580154382,831007071977),(58776389751475726,832841257856),(63279989378846222,832841246194),(63297581564890638,832841246194)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_1_2:tzCell 0 14 21 [(47377037271569678,830374275987),(63139635967366414,831610155519),(58731693851612430,830437416350),(63235293478982926,830372491395),(63279273944093966,830374275987),(63296866130138382,830374281818),(47472862286910734,830728369106),(63235460982707470,830997941319),(58732235017491726,830732180183),(63235834644862222,830356380393),(63279815109973262,2220806061910),(63297407296017678,1042832710689),(47377037623891214,830118291585),(58636036692317454,829862301879),(63139636319687950,829862301879),(58731694203933966,836476583883),(63235293831304462,836476583883),(58775674669045006,830986504280),(63279274296415502,830986498449),(63296866482459918,830986504280),(47377205127615758,829862301879),(63139803823412494,829792394037),(47472862639232270,830116297995),(58731861707658510,829791394046),(63235461335029006,829828295487),(63279441800140046,829792394037),(63297033986184462,829828301318),(58732235369813262,830120076789),(63235834997183758,836474904249),(58776215834924302,830358368747),(63279815462294798,1228973621198),(63297407648339214,1228991227996),(63279987260986638,830356380070),(63297579447031054,1041650101626),(63297648166507790,1460444408176),(47472863293543694,830986399628),(63235461989340430,830986393797),(47473236955698446,830114723013),(58732236024124686,830356368731),(63235835651495182,830356380393),(63279816116606222,2220806061910),(63297408302650638,1042832710689),(58732237483742478,830120274737),(63235837111112974,836478578391),(58776217948853518,2220804064648),(63279817576224014,1228973621198),(63297409762268430,1228991227996),(63279989374915854,2220157844056),(63297581560960270,2218329134115),(63297650280437006,1460426803806),(58636036693693710,831086738847),(63139636321064206,831086738847),(58775674670421262,1029363889694),(63279274297791758,1029365885596),(47377205128992014,837207788325),(58636204197418254,837138072634),(63139803824788750,830474524647),(58731861709034766,830440524086),(63235461336405262,830440518255),(58775842174145806,830440524086),(63279441801516302,830440518255),(63297033987560718,830440524086),(58776215836300558,1029363889694),(63279815463671054,1029365885596),(58776387634992398,1031200547900),(63279987262362894,1031200547900),(63297579448407310,1031200536238),(47377205783303438,831595038813),(63139804479100174,831595038813),(47472863294919950,830982830444),(58731862363346190,830982830444),(63235461990716686,830982824613),(63279442455827726,830982824613),(63297034641872142,830982830444),(58732236025500942,1029918316923),(63235835652871438,1030091199810),(58776216490611982,1239873775315),(63279816117982478,1449250614832),(63297408304026894,1030631931798),(63279987916674318,1239468555047),(63297580102718734,1240009391993),(63297648822195470,1445774230840),(58776217950229774,1029363889694),(63279817577600270,1029365885596),(58776389748921614,1031200547900),(63279989376292110,1031200547900),(63297581562336526,1031200536238),(63279990047380750,1239468555047),(63297582233425166,1240009391993),(63297650952901902,1447610454220),(47472863297475854,1040383844743),(63235461993272590,1040387729583),(47473236959630606,1042832722351),(58732236028056846,2220227854102),(63235835655427342,1042832722351),(63279816120538382,2220806061910),(63297408306582798,1042832710689),(58732237487674638,2218395164019),(63235837115045134,1228450490177),(58776217952785678,2220804064648),(63279817580156174,2218363041363),(63297409766200590,1228991222165),(63279989378848014,2220157844056),(63297581564892430,2218329134115),(63297650284369166,1447610564703)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_1_3:tzCell 0 14 42 [(58636204197423630,830356363216),(63139803824794126,830367978091),(58775842174151182,830358367124),(63279441801521678,830360839723),(47377205783308814,829897299874),(58636204851735054,837090792590),(63139804479105550,829897299874),(58731862363351566,831578808736),(63235461990722062,831592412322),(58775842828462606,2416586421830),(63279442455833102,832191028750),(63297034641877518,832204634478),(58776216490617358,830970587138),(63279816117987854,830973059754),(58776388289309198,832807245956),(63279987916679694,832807234294),(63297580102724110,832807234294),(47377205785864718,2419033330396),(47472863297481230,2419161821020),(58731862365907470,2418422976608),(63235461993277966,2419161821020),(58732236028062222,2418515775392),(63235835655432718,831660430937),(58776216493173262,2417810861552),(63279816120543758,2419127890448),(63297408306588174,832272653093),(58776217952791054,831004599344),(63279817580161550,831007071977),(58776389751482894,832841257856),(63279989378853390,832841246194),(63297581564897806,832841246194)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_1_4:tzCell 0 14 81 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_1_5:tzCell 0 14 168 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_1_6:tzCell 0 14 208 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_1_7:tzCell 0 14 224 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_2_2:tzCell 0 21 21 [(63235293478982933,830362624297),(47377037623891221,831582674977),(63139636319687957,831590627712),(58731694203933973,832193005441),(63235293831304469,832193005441),(63279274296415509,831590627712),(63296866482459925,832202849562),(47472862639232277,830970581629),(63235461335029013,830974844328),(58732235369813269,832193027149),(63235834997183765,833419448493),(63279815462294805,831587058528),(63297407648339221,833419448493),(47377037625267477,837190828867),(58636036693693717,831733848821),(63139636321064213,831733848821),(58731694205310229,1250415141987),(58775674670421269,1251027363531),(63279274297791765,1251027361695),(47377205128992021,831644832809),(63139803824788757,831658646327),(47472862640608533,832276024265),(58731861709034773,832257052823),(63235461336405269,832257052823),(63279441801516309,831658646327),(63297033987560725,832270868177),(58732235371189525,1250415141987),(58776215836300565,1251027363531),(63279815463671061,1251027361695),(63279987262362901,831658646327),(63297579448407317,832270868177),(47472863294919957,831004593835),(63235461990716693,831008856551),(47473236957074709,833453472055),(58732236025500949,832227039355),(63235835652871445,833453460393),(63279816117982485,831621070751),(63297408304026901,833453460393),(58732237485118741,833553514165),(58776217950229781,832293069259),(63279817577600277,833521379847),(63279989376292117,831655077143),(63297581562336533,833487472599)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_2_3:tzCell 0 21 42 [(58636036693699093,2419167378575),(47377205128997397,1432266705409),(58636204197423637,1426811614607),(63139803824794133,1426811614607),(58731861709040149,2419135244257),(58775842174151189,2419167378575),(63279441801521685,2419167378575),(47377205783308821,1228361419001),(63139804479105557,1228377221230),(47472863294925333,2417878891489),(58731862363351573,1228973639015),(63235461990722069,1228973639015),(63279442455833109,1228377221230),(63297034641877525,1228989443080),(58732236025506325,2419101337009),(58776216490617365,2419165582321),(63279816117987861,2419165582321),(63279987916679701,1228377221230),(63297580102724117,1228989443080),(47472863297481237,1029363884185),(63235461993277973,1029368146918),(47473236959635989,1031812762099),(58732236028062229,1030586329705),(63235835655432725,1031812750437),(63279816120543765,1029980361118),(63297408306588181,1031812750437),(58732237487680021,1031912804209),(58776217952791061,1030652359609),(63279817580161557,1031880669891),(63279989378853397,1030014367510),(63297581564897813,1031846762643)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_2_4:tzCell 0 21 81 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_2_5:tzCell 0 21 168 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_2_6:tzCell 0 21 208 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_2_7:tzCell 0 21 224 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_3_3:tzCell 0 42 42 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_3_4:tzCell 0 42 81 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_3_5:tzCell 0 42 168 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_3_6:tzCell 0 42 208 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_3_7:tzCell 0 42 224 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_4_4:tzCell 0 81 81 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_4_5:tzCell 0 81 168 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_4_6:tzCell 0 81 208 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_4_7:tzCell 0 81 224 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_5_5:tzCell 0 168 168 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_5_6:tzCell 0 168 208 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_5_7:tzCell 0 168 224 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_6_6:tzCell 0 208 208 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_6_7:tzCell 0 208 224 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_0_7_7:tzCell 0 224 224 []:=by unfold tzCell;decide

set_option maxHeartbeats 3000000 in
theorem tzCover0 (a b:Nat) (ha:a∈tzTypes 0) (hb:b∈tzTypes 0) (hab:a≤b):
    ∃ R,tzCell 0 a b R:=by
  change a∈[7, 14, 21, 42, 81, 168, 208, 224] at ha
  change b∈[7, 14, 21, 42, 81, 168, 208, 224] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try omega
  · exact ⟨_,tzCell_0_0_0⟩
  · exact ⟨_,tzCell_0_0_1⟩
  · exact ⟨_,tzCell_0_0_2⟩
  · exact ⟨_,tzCell_0_0_3⟩
  · exact ⟨_,tzCell_0_0_4⟩
  · exact ⟨_,tzCell_0_0_5⟩
  · exact ⟨_,tzCell_0_0_6⟩
  · exact ⟨_,tzCell_0_0_7⟩
  · exact ⟨_,tzCell_0_1_1⟩
  · exact ⟨_,tzCell_0_1_2⟩
  · exact ⟨_,tzCell_0_1_3⟩
  · exact ⟨_,tzCell_0_1_4⟩
  · exact ⟨_,tzCell_0_1_5⟩
  · exact ⟨_,tzCell_0_1_6⟩
  · exact ⟨_,tzCell_0_1_7⟩
  · exact ⟨_,tzCell_0_2_2⟩
  · exact ⟨_,tzCell_0_2_3⟩
  · exact ⟨_,tzCell_0_2_4⟩
  · exact ⟨_,tzCell_0_2_5⟩
  · exact ⟨_,tzCell_0_2_6⟩
  · exact ⟨_,tzCell_0_2_7⟩
  · exact ⟨_,tzCell_0_3_3⟩
  · exact ⟨_,tzCell_0_3_4⟩
  · exact ⟨_,tzCell_0_3_5⟩
  · exact ⟨_,tzCell_0_3_6⟩
  · exact ⟨_,tzCell_0_3_7⟩
  · exact ⟨_,tzCell_0_4_4⟩
  · exact ⟨_,tzCell_0_4_5⟩
  · exact ⟨_,tzCell_0_4_6⟩
  · exact ⟨_,tzCell_0_4_7⟩
  · exact ⟨_,tzCell_0_5_5⟩
  · exact ⟨_,tzCell_0_5_6⟩
  · exact ⟨_,tzCell_0_5_7⟩
  · exact ⟨_,tzCell_0_6_6⟩
  · exact ⟨_,tzCell_0_6_7⟩
  · exact ⟨_,tzCell_0_7_7⟩

end

section
open Finset SimpleGraph
open scoped BigOperators

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem tzTypeCell1:∀ p:Fin 256,tzTypeB 1 p.val=true→p.val∈tzTypes 1:=by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_0_0:tzCell 1 15 15 [(36383080752025359,832208941195),(36383080752877327,832567054712),(36383081222639375,832566950366),(36383124172312335,832310971710),(36452393404862223,832310971710),(67696115819745039,831664733625)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_0_1:tzCell 1 15 28 [(36383080752880655,837119975947),(36383081222642703,830155085943),(36383124172315663,830154286960),(36452393404865551,836480560625),(67696115819748367,831087369207),(36383081224477711,831379528589),(36383124174150671,831990693345),(36452393406700559,832565128173),(67696115821583375,830476309239),(36383124341922831,831991638137),(36452393574472719,832527441808),(67696115989355535,831088412973),(36452664157412367,832564183415),(67696386572295183,831630719331),(67818432362978319,1645807159083)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_0_2:tzCell 1 15 56 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_0_3:tzCell 1 15 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_0_4:tzCell 1 15 129 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_0_5:tzCell 1 15 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_1_1:tzCell 1 28 28 [(67696115819748380,830970330927),(67696115821583388,831609336958),(36452393574472732,832266457575),(67696115989355548,831074560341),(67696386572295196,831620651001),(67818432362978332,830970557980)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_1_2:tzCell 1 28 56 [(67696115821590556,831609336958),(36452393574479900,832191008992),(67696115989362716,829850148160),(67696386572302364,833417430778),(67818432362985500,830970557980),(67696115990018076,831138805655),(67696386572957724,1027525242592),(67818432363640860,830524690277),(67696387629922332,831779374732),(67818433420605468,831167148904),(67818910161975324,2419167852617)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_1_3:tzCell 1 28 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_1_4:tzCell 1 28 129 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_1_5:tzCell 1 28 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_2_2:tzCell 1 56 56 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_2_3:tzCell 1 56 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_2_4:tzCell 1 56 129 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_2_5:tzCell 1 56 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_3_3:tzCell 1 66 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_3_4:tzCell 1 66 129 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_3_5:tzCell 1 66 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_4_4:tzCell 1 129 129 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_4_5:tzCell 1 129 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_1_5_5:tzCell 1 240 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 3000000 in
theorem tzCover1 (a b:Nat) (ha:a∈tzTypes 1) (hb:b∈tzTypes 1) (hab:a≤b):
    ∃ R,tzCell 1 a b R:=by
  change a∈[15, 28, 56, 66, 129, 240] at ha
  change b∈[15, 28, 56, 66, 129, 240] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> try omega
  · exact ⟨_,tzCell_1_0_0⟩
  · exact ⟨_,tzCell_1_0_1⟩
  · exact ⟨_,tzCell_1_0_2⟩
  · exact ⟨_,tzCell_1_0_3⟩
  · exact ⟨_,tzCell_1_0_4⟩
  · exact ⟨_,tzCell_1_0_5⟩
  · exact ⟨_,tzCell_1_1_1⟩
  · exact ⟨_,tzCell_1_1_2⟩
  · exact ⟨_,tzCell_1_1_3⟩
  · exact ⟨_,tzCell_1_1_4⟩
  · exact ⟨_,tzCell_1_1_5⟩
  · exact ⟨_,tzCell_1_2_2⟩
  · exact ⟨_,tzCell_1_2_3⟩
  · exact ⟨_,tzCell_1_2_4⟩
  · exact ⟨_,tzCell_1_2_5⟩
  · exact ⟨_,tzCell_1_3_3⟩
  · exact ⟨_,tzCell_1_3_4⟩
  · exact ⟨_,tzCell_1_3_5⟩
  · exact ⟨_,tzCell_1_4_4⟩
  · exact ⟨_,tzCell_1_4_5⟩
  · exact ⟨_,tzCell_1_5_5⟩

end

section
open Finset SimpleGraph
open scoped BigOperators

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem tzTypeCell2:∀ p:Fin 256,tzTypeB 2 p.val=true→p.val∈tzTypes 2:=by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_2_0_0:tzCell 2 15 15 [(67626803166908175,829862091909),(67626803167760143,830474314371),(67626803637522191,837187154726),(67626846587195151,831592933479),(67818161610428175,830440523762)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_2_0_1:tzCell 2 15 28 [(67626803167763471,831610155519),(67626803637525519,829862301879),(67626846587198479,829792394037),(67818161610431503,829828301318),(67626803639360527,831086738847),(67626846589033487,830474524647),(67818161612266511,830440524086),(67626846756805647,831595038813),(67818161780038671,830982830444),(67818909104348175,1446386030985)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_2_0_2:tzCell 2 15 56 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_2_0_3:tzCell 2 15 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_2_0_4:tzCell 2 15 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_2_1_1:tzCell 2 28 28 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_2_1_2:tzCell 2 28 56 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_2_1_3:tzCell 2 28 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_2_1_4:tzCell 2 28 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_2_2_2:tzCell 2 56 56 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_2_2_3:tzCell 2 56 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_2_2_4:tzCell 2 56 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_2_3_3:tzCell 2 66 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_2_3_4:tzCell 2 66 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_2_4_4:tzCell 2 240 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 3000000 in
theorem tzCover2 (a b:Nat) (ha:a∈tzTypes 2) (hb:b∈tzTypes 2) (hab:a≤b):
    ∃ R,tzCell 2 a b R:=by
  change a∈[15, 28, 56, 66, 240] at ha
  change b∈[15, 28, 56, 66, 240] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl <;> try omega
  · exact ⟨_,tzCell_2_0_0⟩
  · exact ⟨_,tzCell_2_0_1⟩
  · exact ⟨_,tzCell_2_0_2⟩
  · exact ⟨_,tzCell_2_0_3⟩
  · exact ⟨_,tzCell_2_0_4⟩
  · exact ⟨_,tzCell_2_1_1⟩
  · exact ⟨_,tzCell_2_1_2⟩
  · exact ⟨_,tzCell_2_1_3⟩
  · exact ⟨_,tzCell_2_1_4⟩
  · exact ⟨_,tzCell_2_2_2⟩
  · exact ⟨_,tzCell_2_2_3⟩
  · exact ⟨_,tzCell_2_2_4⟩
  · exact ⟨_,tzCell_2_3_3⟩
  · exact ⟨_,tzCell_2_3_4⟩
  · exact ⟨_,tzCell_2_4_4⟩

end

section
open Finset SimpleGraph
open scoped BigOperators

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem tzTypeCell3:∀ p:Fin 256,tzTypeB 3 p.val=true→p.val∈tzTypes 3:=by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_3_0_0:tzCell 3 15 15 [(67818118190141199,830986503956),(67818118190993167,830374281818),(67818118660755215,830986504280),(67818908934737679,1460438734287)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_3_0_1:tzCell 3 15 28 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_3_0_2:tzCell 3 15 56 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_3_0_3:tzCell 3 15 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_3_1_1:tzCell 3 28 28 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_3_1_2:tzCell 3 28 56 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_3_1_3:tzCell 3 28 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_3_2_2:tzCell 3 56 56 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_3_2_3:tzCell 3 56 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_3_3_3:tzCell 3 240 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 3000000 in
theorem tzCover3 (a b:Nat) (ha:a∈tzTypes 3) (hb:b∈tzTypes 3) (hab:a≤b):
    ∃ R,tzCell 3 a b R:=by
  change a∈[15, 28, 56, 240] at ha
  change b∈[15, 28, 56, 240] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> try omega
  · exact ⟨_,tzCell_3_0_0⟩
  · exact ⟨_,tzCell_3_0_1⟩
  · exact ⟨_,tzCell_3_0_2⟩
  · exact ⟨_,tzCell_3_0_3⟩
  · exact ⟨_,tzCell_3_1_1⟩
  · exact ⟨_,tzCell_3_1_2⟩
  · exact ⟨_,tzCell_3_1_3⟩
  · exact ⟨_,tzCell_3_2_2⟩
  · exact ⟨_,tzCell_3_2_3⟩
  · exact ⟨_,tzCell_3_3_3⟩

end

section
open Finset SimpleGraph
open scoped BigOperators

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem tzTypeCell4:∀ p:Fin 256,tzTypeB 4 p.val=true→p.val∈tzTypes 4:=by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_4_0_0:tzCell 4 15 15 [(67818027995827983,829826306756),(67818027996679951,830438529218),(67818028114120463,830980835576),(67818908582416143,829792396303)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_4_0_1:tzCell 4 15 28 [(67818027996683279,830374281818),(67818028114123791,830986504280),(67818908582419471,1667403131115),(67818028114582543,1029379803452),(67818908582878223,1666780967512)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_4_0_2:tzCell 4 15 35 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_4_0_3:tzCell 4 15 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_4_1_1:tzCell 4 28 28 [(67818028114123804,832198965450),(67818028114582556,1251029463051),(67818908582878236,1666790911067)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_4_1_2:tzCell 4 28 35 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_4_1_3:tzCell 4 28 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_4_2_2:tzCell 4 35 35 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_4_2_3:tzCell 4 35 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_4_3_3:tzCell 4 240 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 3000000 in
theorem tzCover4 (a b:Nat) (ha:a∈tzTypes 4) (hb:b∈tzTypes 4) (hab:a≤b):
    ∃ R,tzCell 4 a b R:=by
  change a∈[15, 28, 35, 240] at ha
  change b∈[15, 28, 35, 240] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> try omega
  · exact ⟨_,tzCell_4_0_0⟩
  · exact ⟨_,tzCell_4_0_1⟩
  · exact ⟨_,tzCell_4_0_2⟩
  · exact ⟨_,tzCell_4_0_3⟩
  · exact ⟨_,tzCell_4_1_1⟩
  · exact ⟨_,tzCell_4_1_2⟩
  · exact ⟨_,tzCell_4_1_3⟩
  · exact ⟨_,tzCell_4_2_2⟩
  · exact ⟨_,tzCell_4_2_3⟩
  · exact ⟨_,tzCell_4_3_3⟩

end

section
open Finset SimpleGraph
open scoped BigOperators

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem tzTypeCell5:∀ p:Fin 256,tzTypeB 5 p.val=true→p.val∈tzTypes 5:=by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_5_0_0:tzCell 5 15 15 [(63279986807607055,830356374236),(63297578993651471,830358368421),(58775644368998159,829825298690),(63279243996368655,830964920108),(63296836182413071,829789501875),(63279987025710863,830356380070),(63297579211755279,830358368421),(63297647931232015,829789711485),(58776387515780879,829791601052),(63279987143151375,830356374236),(63297579329195791,830358374254),(58775644369850127,830442308354),(63279243997220623,830442308354),(63296836183265039,830442308354),(63279987026562831,830356380070),(63297579212607247,1251025474287),(63297647932083983,1668015339501),(58775644487290639,831020513408),(63279244114661135,831020513408),(63296836300705551,831268890548),(58776387516632847,830080710790),(63279987144003343,830356380070),(63297579330047759,829780166446),(63297648049524495,830657029030),(58776387517091599,1668019327941),(63279987144462095,1250485267449),(63297579330506511,830358374254)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_5_0_1:tzCell 5 15 28 [(63279243997223951,830374275987),(63296836183268367,830374281818),(58775644487293967,830986504280),(63279244114664463,830986498449),(63296836300708879,830986504280),(63279987144006671,830356380070),(63297579330051087,1041646217514),(63297648049527823,1667403131115),(58775644487752719,1029379803452),(63279244115123215,1029379803452),(58776387517094927,1666780967512),(63279987144465423,1250485261618),(63297579330509839,1027527236782)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_5_0_2:tzCell 5 15 35 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_5_0_3:tzCell 5 15 208 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_5_0_4:tzCell 5 15 224 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_5_1_1:tzCell 5 28 28 [(63279244114664476,831586743600),(63296836300708892,832198965450),(58775644487752732,1251029463051),(63279244115123228,1251029461215),(63279987144465436,831654762215),(63297579330509852,832266984065)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_5_1_2:tzCell 5 28 35 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_5_1_3:tzCell 5 28 208 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_5_1_4:tzCell 5 28 224 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_5_2_2:tzCell 5 35 35 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_5_2_3:tzCell 5 35 208 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_5_2_4:tzCell 5 35 224 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_5_3_3:tzCell 5 208 208 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_5_3_4:tzCell 5 208 224 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_5_4_4:tzCell 5 224 224 []:=by unfold tzCell;decide

set_option maxHeartbeats 3000000 in
theorem tzCover5 (a b:Nat) (ha:a∈tzTypes 5) (hb:b∈tzTypes 5) (hab:a≤b):
    ∃ R,tzCell 5 a b R:=by
  change a∈[15, 28, 35, 208, 224] at ha
  change b∈[15, 28, 35, 208, 224] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl <;> try omega
  · exact ⟨_,tzCell_5_0_0⟩
  · exact ⟨_,tzCell_5_0_1⟩
  · exact ⟨_,tzCell_5_0_2⟩
  · exact ⟨_,tzCell_5_0_3⟩
  · exact ⟨_,tzCell_5_0_4⟩
  · exact ⟨_,tzCell_5_1_1⟩
  · exact ⟨_,tzCell_5_1_2⟩
  · exact ⟨_,tzCell_5_1_3⟩
  · exact ⟨_,tzCell_5_1_4⟩
  · exact ⟨_,tzCell_5_2_2⟩
  · exact ⟨_,tzCell_5_2_3⟩
  · exact ⟨_,tzCell_5_2_4⟩
  · exact ⟨_,tzCell_5_3_3⟩
  · exact ⟨_,tzCell_5_3_4⟩
  · exact ⟨_,tzCell_5_4_4⟩

end

section
open Finset SimpleGraph
open scoped BigOperators

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem tzTypeCell6:∀ p:Fin 256,tzTypeB 6 p.val=true→p.val∈tzTypes 6:=by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_6_0_0:tzCell 6 15 15 [(67625609165999887,831085479297),(67625609166851855,830474314371),(67625609267515151,831086418105),(67625742411501327,831628724463),(67818156946362127,831016839248)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_6_0_1:tzCell 6 15 28 [(67625609166855183,831610155519),(67625609267518479,829862301879),(67625742411504655,829792394037),(67818156946365455,829828301318),(67625609267911695,831086738847),(67625742411897871,830474524647),(67818156946758671,830440524086),(67625742931991567,831595038813),(67818157466852367,830982830444),(67818909086129167,1449422763087)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_6_0_2:tzCell 6 15 34 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_6_0_3:tzCell 6 15 65 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_6_0_4:tzCell 6 15 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_6_1_1:tzCell 6 28 28 [(67625609166855196,831609336957),(67625609267518492,829850148159),(67625742411504668,833417430760),(67818156946365468,830970557979),(67625609267911708,831138805654),(67625742411897884,831620639375),(67818156946758684,830524690276),(67625742931991580,831779374731),(67818157466852380,831167148903),(67818909086129180,1449477142959)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_6_1_2:tzCell 6 28 34 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_6_1_3:tzCell 6 28 65 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_6_1_4:tzCell 6 28 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_6_2_2:tzCell 6 34 34 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_6_2_3:tzCell 6 34 65 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_6_2_4:tzCell 6 34 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_6_3_3:tzCell 6 65 65 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_6_3_4:tzCell 6 65 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_6_4_4:tzCell 6 240 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 3000000 in
theorem tzCover6 (a b:Nat) (ha:a∈tzTypes 6) (hb:b∈tzTypes 6) (hab:a≤b):
    ∃ R,tzCell 6 a b R:=by
  change a∈[15, 28, 34, 65, 240] at ha
  change b∈[15, 28, 34, 65, 240] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl <;> try omega
  · exact ⟨_,tzCell_6_0_0⟩
  · exact ⟨_,tzCell_6_0_1⟩
  · exact ⟨_,tzCell_6_0_2⟩
  · exact ⟨_,tzCell_6_0_3⟩
  · exact ⟨_,tzCell_6_0_4⟩
  · exact ⟨_,tzCell_6_1_1⟩
  · exact ⟨_,tzCell_6_1_2⟩
  · exact ⟨_,tzCell_6_1_3⟩
  · exact ⟨_,tzCell_6_1_4⟩
  · exact ⟨_,tzCell_6_2_2⟩
  · exact ⟨_,tzCell_6_2_3⟩
  · exact ⟨_,tzCell_6_2_4⟩
  · exact ⟨_,tzCell_6_3_3⟩
  · exact ⟨_,tzCell_6_3_4⟩
  · exact ⟨_,tzCell_6_4_4⟩

end

section
open Finset SimpleGraph
open scoped BigOperators

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem tzTypeCell7:∀ p:Fin 256,tzTypeB 7 p.val=true→p.val∈tzTypes 7:=by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_7_0_0:tzCell 7 15 15 [(67818023700860687,829826306756),(67818023701712655,830438529218),(67818023802375951,830980835576),(67818908565638927,829792396303)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_7_0_1:tzCell 7 15 28 [(67818023701715983,830374281818),(67818023802379279,830986504280),(67818908565642255,1037934976030)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_7_0_2:tzCell 7 15 34 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_7_0_3:tzCell 7 15 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_7_1_1:tzCell 7 28 28 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_7_1_2:tzCell 7 28 34 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_7_1_3:tzCell 7 28 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_7_2_2:tzCell 7 34 34 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_7_2_3:tzCell 7 34 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_7_3_3:tzCell 7 240 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 3000000 in
theorem tzCover7 (a b:Nat) (ha:a∈tzTypes 7) (hb:b∈tzTypes 7) (hab:a≤b):
    ∃ R,tzCell 7 a b R:=by
  change a∈[15, 28, 34, 240] at ha
  change b∈[15, 28, 34, 240] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> try omega
  · exact ⟨_,tzCell_7_0_0⟩
  · exact ⟨_,tzCell_7_0_1⟩
  · exact ⟨_,tzCell_7_0_2⟩
  · exact ⟨_,tzCell_7_0_3⟩
  · exact ⟨_,tzCell_7_1_1⟩
  · exact ⟨_,tzCell_7_1_2⟩
  · exact ⟨_,tzCell_7_1_3⟩
  · exact ⟨_,tzCell_7_2_2⟩
  · exact ⟨_,tzCell_7_2_3⟩
  · exact ⟨_,tzCell_7_3_3⟩

end

section
open Finset SimpleGraph
open scoped BigOperators

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem tzTypeCell8:∀ p:Fin 256,tzTypeB 8 p.val=true→p.val∈tzTypes 8:=by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_8_0_0:tzCell 8 15 15 [(67818908464123663,830374278253),(67818908464975631,1668015339501)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_8_0_1:tzCell 8 15 28 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_8_0_2:tzCell 8 15 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_8_1_1:tzCell 8 28 28 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_8_1_2:tzCell 8 28 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_8_2_2:tzCell 8 240 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 3000000 in
theorem tzCover8 (a b:Nat) (ha:a∈tzTypes 8) (hb:b∈tzTypes 8) (hab:a≤b):
    ∃ R,tzCell 8 a b R:=by
  change a∈[15, 28, 240] at ha
  change b∈[15, 28, 240] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> try omega
  · exact ⟨_,tzCell_8_0_0⟩
  · exact ⟨_,tzCell_8_0_1⟩
  · exact ⟨_,tzCell_8_0_2⟩
  · exact ⟨_,tzCell_8_1_1⟩
  · exact ⟨_,tzCell_8_1_2⟩
  · exact ⟨_,tzCell_8_2_2⟩

end

section
open Finset SimpleGraph
open scoped BigOperators

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem tzTypeCell9:∀ p:Fin 256,tzTypeB 9 p.val=true→p.val∈tzTypes 9:=by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_0_0:tzCell 9 15 15 [(36382994785570575,836609681436),(36382994786160399,832567953128),(36382994987486991,832567154145),(36383123836505871,836002388770),(36452393069055759,836615349797),(67696115483938575,830439556137)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_0_1:tzCell 9 15 24 [(36382994786162703,837119975947),(36382994987489295,830155085943),(36383123836508175,830154286960),(36452393069058063,836480560625),(67696115483940879,831087369207),(36382994988275727,831379528589),(36383123837294607,831990693345),(36452393069844495,832565128173),(67696115484727311,830476309239),(36383124340611087,831991638137),(36452393573160975,832527441808),(67696115988043791,831088412973),(36452664156100623,832564183415),(67696386570983439,831630719331),(67818432361666575,1634821210731)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_0_2:tzCell 9 15 36 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_0_3:tzCell 9 15 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_0_4:tzCell 9 15 129 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_0_5:tzCell 9 15 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_1_1:tzCell 9 24 24 [(67696115483940888,832936127964),(67696115484727320,832363459878),(67696115988043800,832363069133),(67696386570983448,833553496972),(67818432361666584,832941796325)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_1_2:tzCell 9 24 36 [(67696115484730392,831609336958),(67696115988046872,829850148160),(67696386570986520,833417430778),(67818432361669656,830970557980),(67696115990012952,831138805655),(67696386572952600,1032422952736),(67818432363635736,830524690277),(67696387629917208,831779374732),(67818433420600344,831167148904),(67818910161970200,1428019667086)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_1_3:tzCell 9 24 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_1_4:tzCell 9 24 129 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_1_5:tzCell 9 24 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_2_2:tzCell 9 36 36 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_2_3:tzCell 9 36 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_2_4:tzCell 9 36 129 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_2_5:tzCell 9 36 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_3_3:tzCell 9 66 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_3_4:tzCell 9 66 129 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_3_5:tzCell 9 66 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_4_4:tzCell 9 129 129 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_4_5:tzCell 9 129 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_9_5_5:tzCell 9 240 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 3000000 in
theorem tzCover9 (a b:Nat) (ha:a∈tzTypes 9) (hb:b∈tzTypes 9) (hab:a≤b):
    ∃ R,tzCell 9 a b R:=by
  change a∈[15, 24, 36, 66, 129, 240] at ha
  change b∈[15, 24, 36, 66, 129, 240] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> try omega
  · exact ⟨_,tzCell_9_0_0⟩
  · exact ⟨_,tzCell_9_0_1⟩
  · exact ⟨_,tzCell_9_0_2⟩
  · exact ⟨_,tzCell_9_0_3⟩
  · exact ⟨_,tzCell_9_0_4⟩
  · exact ⟨_,tzCell_9_0_5⟩
  · exact ⟨_,tzCell_9_1_1⟩
  · exact ⟨_,tzCell_9_1_2⟩
  · exact ⟨_,tzCell_9_1_3⟩
  · exact ⟨_,tzCell_9_1_4⟩
  · exact ⟨_,tzCell_9_1_5⟩
  · exact ⟨_,tzCell_9_2_2⟩
  · exact ⟨_,tzCell_9_2_3⟩
  · exact ⟨_,tzCell_9_2_4⟩
  · exact ⟨_,tzCell_9_2_5⟩
  · exact ⟨_,tzCell_9_3_3⟩
  · exact ⟨_,tzCell_9_3_4⟩
  · exact ⟨_,tzCell_9_3_5⟩
  · exact ⟨_,tzCell_9_4_4⟩
  · exact ⟨_,tzCell_9_4_5⟩
  · exact ⟨_,tzCell_9_5_5⟩

end

section
open Finset SimpleGraph
open scoped BigOperators

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem tzTypeCell10:∀ p:Fin 256,tzTypeB 10 p.val=true→p.val∈tzTypes 10:=by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_10_0_0:tzCell 10 15 15 [(67626717200453391,831085479297),(67626717201043215,830474314371),(67626717402369807,831086418105),(67626846251388687,831628724463),(67818161274621711,831016839248)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_10_0_1:tzCell 10 15 24 [(67626717201045519,831610155519),(67626717402372111,829862301879),(67626846251390991,829792394037),(67818161274624015,829828301318),(67626717403158543,831086738847),(67626846252177423,830474524647),(67818161275410447,830440524086),(67626846755493903,831595038813),(67818161778726927,830982830444),(67818909103036431,1435978290441)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_10_0_2:tzCell 10 15 36 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_10_0_3:tzCell 10 15 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_10_0_4:tzCell 10 15 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_10_1_1:tzCell 10 24 24 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_10_1_2:tzCell 10 24 36 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_10_1_3:tzCell 10 24 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_10_1_4:tzCell 10 24 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_10_2_2:tzCell 10 36 36 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_10_2_3:tzCell 10 36 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_10_2_4:tzCell 10 36 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_10_3_3:tzCell 10 66 66 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_10_3_4:tzCell 10 66 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_10_4_4:tzCell 10 240 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 3000000 in
theorem tzCover10 (a b:Nat) (ha:a∈tzTypes 10) (hb:b∈tzTypes 10) (hab:a≤b):
    ∃ R,tzCell 10 a b R:=by
  change a∈[15, 24, 36, 66, 240] at ha
  change b∈[15, 24, 36, 66, 240] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl <;> try omega
  · exact ⟨_,tzCell_10_0_0⟩
  · exact ⟨_,tzCell_10_0_1⟩
  · exact ⟨_,tzCell_10_0_2⟩
  · exact ⟨_,tzCell_10_0_3⟩
  · exact ⟨_,tzCell_10_0_4⟩
  · exact ⟨_,tzCell_10_1_1⟩
  · exact ⟨_,tzCell_10_1_2⟩
  · exact ⟨_,tzCell_10_1_3⟩
  · exact ⟨_,tzCell_10_1_4⟩
  · exact ⟨_,tzCell_10_2_2⟩
  · exact ⟨_,tzCell_10_2_3⟩
  · exact ⟨_,tzCell_10_2_4⟩
  · exact ⟨_,tzCell_10_3_3⟩
  · exact ⟨_,tzCell_10_3_4⟩
  · exact ⟨_,tzCell_10_4_4⟩

end

section
open Finset SimpleGraph
open scoped BigOperators

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem tzTypeCell11:∀ p:Fin 256,tzTypeB 11 p.val=true→p.val∈tzTypes 11:=by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_11_0_0:tzCell 11 15 15 [(67818032223686415,829826306756),(67818032224276239,830438529218),(67818032425602831,830980835576),(67818908598931215,829792396303)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_11_0_1:tzCell 11 15 24 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_11_0_2:tzCell 11 15 36 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_11_0_3:tzCell 11 15 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_11_1_1:tzCell 11 24 24 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_11_1_2:tzCell 11 24 36 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_11_1_3:tzCell 11 24 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_11_2_2:tzCell 11 36 36 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_11_2_3:tzCell 11 36 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_11_3_3:tzCell 11 240 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 3000000 in
theorem tzCover11 (a b:Nat) (ha:a∈tzTypes 11) (hb:b∈tzTypes 11) (hab:a≤b):
    ∃ R,tzCell 11 a b R:=by
  change a∈[15, 24, 36, 240] at ha
  change b∈[15, 24, 36, 240] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> try omega
  · exact ⟨_,tzCell_11_0_0⟩
  · exact ⟨_,tzCell_11_0_1⟩
  · exact ⟨_,tzCell_11_0_2⟩
  · exact ⟨_,tzCell_11_0_3⟩
  · exact ⟨_,tzCell_11_1_1⟩
  · exact ⟨_,tzCell_11_1_2⟩
  · exact ⟨_,tzCell_11_1_3⟩
  · exact ⟨_,tzCell_11_2_2⟩
  · exact ⟨_,tzCell_11_2_3⟩
  · exact ⟨_,tzCell_11_3_3⟩

end

section
open Finset SimpleGraph
open scoped BigOperators

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem tzTypeCell12:∀ p:Fin 256,tzTypeB 12 p.val=true→p.val∈tzTypes 12:=by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_12_0_0:tzCell 12 15 15 [(67818908397014799,830374278253)]:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_12_0_1:tzCell 12 15 24 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_12_0_2:tzCell 12 15 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_12_1_1:tzCell 12 24 24 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_12_1_2:tzCell 12 24 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_12_2_2:tzCell 12 240 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 3000000 in
theorem tzCover12 (a b:Nat) (ha:a∈tzTypes 12) (hb:b∈tzTypes 12) (hab:a≤b):
    ∃ R,tzCell 12 a b R:=by
  change a∈[15, 24, 240] at ha
  change b∈[15, 24, 240] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> try omega
  · exact ⟨_,tzCell_12_0_0⟩
  · exact ⟨_,tzCell_12_0_1⟩
  · exact ⟨_,tzCell_12_0_2⟩
  · exact ⟨_,tzCell_12_1_1⟩
  · exact ⟨_,tzCell_12_1_2⟩
  · exact ⟨_,tzCell_12_2_2⟩

end

section
open Finset SimpleGraph
open scoped BigOperators

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
theorem tzTypeCell13:∀ p:Fin 256,tzTypeB 13 p.val=true→p.val∈tzTypes 13:=by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_13_0_0:tzCell 13 15 15 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_13_0_1:tzCell 13 15 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem tzCell_13_1_1:tzCell 13 240 240 []:=by unfold tzCell;decide

set_option maxHeartbeats 3000000 in
theorem tzCover13 (a b:Nat) (ha:a∈tzTypes 13) (hb:b∈tzTypes 13) (hab:a≤b):
    ∃ R,tzCell 13 a b R:=by
  change a∈[15, 240] at ha
  change b∈[15, 240] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> try omega
  · exact ⟨_,tzCell_13_0_0⟩
  · exact ⟨_,tzCell_13_0_1⟩
  · exact ⟨_,tzCell_13_1_1⟩

end

section

open Finset SimpleGraph
open scoped BigOperators
theorem tzTypeComplete (k:Fin 14) (p:Fin 256) (h:tzTypeProp k p.val):p.val∈tzTypes k:=by
  have H:∀ k:Fin 14,∀ p:Fin 256,tzTypeB k p.val=true→p.val∈tzTypes k:=by
    intro k
    fin_cases k
    · exact tzTypeCell0
    · exact tzTypeCell1
    · exact tzTypeCell2
    · exact tzTypeCell3
    · exact tzTypeCell4
    · exact tzTypeCell5
    · exact tzTypeCell6
    · exact tzTypeCell7
    · exact tzTypeCell8
    · exact tzTypeCell9
    · exact tzTypeCell10
    · exact tzTypeCell11
    · exact tzTypeCell12
    · exact tzTypeCell13

  exact H k p (@decide_eq_true _ (tzTypeDec k p.val) h)
theorem tzComplete (k:Fin 14) (L:List Nat) (hlen:L.length=7) (hs:L.Pairwise (·≤·))
    (hm:∀ a∈L,a∈tzTypes k) (hv:tzValid k L=true):∃ c,tzGood k L c:=by
  have H:∀ k:Fin 14,∀ a b:Nat,a∈tzTypes k→b∈tzTypes k→a≤b→∃ R,tzCell k a b R:=by
    intro k
    fin_cases k
    · exact tzCover0
    · exact tzCover1
    · exact tzCover2
    · exact tzCover3
    · exact tzCover4
    · exact tzCover5
    · exact tzCover6
    · exact tzCover7
    · exact tzCover8
    · exact tzCover9
    · exact tzCover10
    · exact tzCover11
    · exact tzCover12
    · exact tzCover13

  cases L with
  | nil=>simp at hlen
  | cons a L=>
    cases L with
    | nil=>simp at hlen
    | cons b L=>
      simp only [List.length_cons] at hlen
      have hs':=List.pairwise_cons.mp hs
      have hs'':=List.pairwise_cons.mp hs'.2
      obtain ⟨R,hR⟩:=H k a b (hm a (by simp)) (hm b (by simp)) (hs'.1 b (by simp))
      have hl:=tzGenComplete k L b hs''.2 hs''.1 (fun a ha=>hm a (by simp [ha]))
      have h5:L.length=5:=by omega
      rw [h5] at hl
      exact tzCellSound k a b R hR L hl hv

end

section
open Finset SimpleGraph
open scoped Classical BigOperators

theorem tzCommon {V:Type*} (P:SimpleGraph V)
    (hm:Maximal (fun D:SimpleGraph V=>D.CliqueFree 3) P)
    {x y:V} (hne:x≠y) (hn:¬P.Adj x y):∃ z,P.Adj x z∧P.Adj y z:=by
  classical
  obtain ⟨s,hx,hy,hX,hY⟩:=P.exists_of_maximal_cliqueFree_not_adj (n:=2) hm hne hn
  have hs:s.card=1:=by
    have h:=hX.card_eq
    rw [card_insert_of_notMem hx] at h
    omega
  obtain ⟨z,hz⟩:=card_pos.mp (show 0<s.card by omega)
  refine ⟨z,hX.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (fun he=>hx (he.symm ▸ hz)),
     hY.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (fun he=>hy (he.symm ▸ hz))⟩

abbrev tzV:=Fin 3⊕(Fin 7⊕Fin 8)
def tzT (i:Fin 3):tzV:=Sum.inl i
def tzD (i:Fin 7):tzV:=Sum.inr (Sum.inl i)
def tzR (i:Fin 8):tzV:=Sum.inr (Sum.inr i)

set_option maxHeartbeats 2000000 in
theorem tzData (Q:SimpleGraph tzV)
    (hm:Maximal (fun D:SimpleGraph tzV=>D.CliqueFree 3) Q)
    (hα:∀ A:Finset tzV,Q.IsIndepSet (A:Set tzV)→A.card≤7)
    (hTT:∀ i j:Fin 3,¬Q.Adj (tzT i) (tzT j))
    (hTN:∀ i:Fin 3,∀ j:Fin 7,Q.Adj (tzT i) (tzD j))
    (hTX:∀ i:Fin 3,∀ j:Fin 8,¬Q.Adj (tzT i) (tzR j))
    (hNN:∀ i j:Fin 7,¬Q.Adj (tzD i) (tzD j))
    (hXα:∀ A:Finset (Fin 8),(∀ i∈A,∀ j∈A,¬Q.Adj (tzR i) (tzR j))→A.card≤4)
    (hNX:∀ i:Fin 7,∀ x:Fin 8,¬Q.Adj (tzD i) (tzR x)→
      ∃ y:Fin 8,Q.Adj (tzD i) (tzR y) ∧ Q.Adj (tzR x) (tzR y))
    (k:Fin 14) (e:Fin 8≃Fin 8)
    (hbase:∀ i j:Fin 8,Q.Adj (tzR (e.symm i)) (tzR (e.symm j))↔tcMask (txBase k) i j=true)
    (htype:∀ p:Fin 256,tzTypeProp k p.val→p.val∈tzTypes k):
    ∃ L:List Nat,L.length=7 ∧ L.Pairwise (·≤·) ∧ (∀ p∈L,p∈tzTypes k) ∧ tzValid k L=true ∧
      ∃ s:Fin 7≃Fin 7,∀ i:Fin 7,∀ j:Fin 8,((L[i.val]?.getD 0).testBit j.val=true↔Q.Adj (tzD (s i)) (tzR (e.symm j))):=by
  classical
  let r:Fin 8↪tzV:=⟨fun i=>tzR (e.symm i),Sum.inr_injective.comp (Sum.inr_injective.comp e.symm.injective)⟩
  let N:Fin 7↪tzV:=⟨tzD,Sum.inr_injective.comp Sum.inl_injective⟩
  have hdis (i:Fin 7) (j:Fin 8):N i≠r j:=by
    intro he
    change Sum.inr (Sum.inl i) = (Sum.inr (Sum.inr (e.symm j)):tzV) at he
    have H:=Sum.inr_injective he
    cases H
  let code (x:Fin 7):Nat:=wcTag8 (fun i=>decide (Q.Adj (N x) (r i)))
  have hbit (x:Fin 7) (i:Fin 8):(code x).testBit i.val=true↔Q.Adj (N x) (r i):=by
    rw [show (code x).testBit i.val=decide (Q.Adj (N x) (r i)) from wcTag8Bit _ i]
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  have hcodeLt (x:Fin 7):code x<256:=wcTag8Bound 8 _ (fun i h=>by have hi:=i.isLt;change (8 : Nat) ≤ i.val at h;omega)
  let l:List (Fin 7):=(univ:Finset (Fin 7)).toList.mergeSort (fun a b=>decide (code a≤code b))
  let L:=l.map code
  have hp:l.Perm (univ:Finset (Fin 7)).toList:=List.mergeSort_perm _ _
  have hl:l.length=7:=hp.length_eq.trans (by simp)
  have hnL:l.Nodup:=hp.nodup_iff.mpr (univ:Finset (Fin 7)).nodup_toList
  have hlen:L.length=7:=by simp [L,hl]
  have hsort:L.Pairwise (·≤·):=by
    apply List.pairwise_map.mpr
    apply (List.pairwise_mergeSort (le:=fun a b:Fin 7=>decide (code a≤code b))
      (fun a b c hab hbc=>decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b=>by rcases le_total (code a) (code b) with h|h <;> simp [h]) _).imp
    exact fun h=>of_decide_eq_true h
  have hRα (A:Finset (Fin 8)) (hA:∀ i∈A,∀ j∈A,¬Q.Adj (r i) (r j)):A.card≤4:=by
    have HI:∀ i∈A.map e.symm.toEmbedding,∀ j∈A.map e.symm.toEmbedding,¬Q.Adj (tzR i) (tzR j):=by
      intro i hi j hj
      obtain ⟨a,ha,rfl⟩:=mem_map.mp hi
      obtain ⟨b,hb,rfl⟩:=mem_map.mp hj
      exact hA a ha b hb
    have H:=hXα _ HI
    simpa using H
  have htypes (x:Fin 7):tzTypeProp k (code x):=by
    let A:=trSet 8 (code x)
    have hA (i:Fin 8):i∈A↔Q.Adj (N x) (r i):=by
      exact (show i∈A↔(code x).testBit i.val=true by simp [A,trSet]).trans (hbit x i)
    have hdom (i:Fin 8) (hi:i∉A):∃ j∈A,tcMask (txBase k) i j=true:=by
      obtain ⟨y,h1,h2⟩:=hNX x (e.symm i) (fun had=>hi ((hA i).mpr had))
      refine ⟨e y,?_,?_⟩
      · exact (hA _).mpr (by change Q.Adj (tzD x) (tzR (e.symm (e y))); simpa using h1)
      · exact (hbase _ _).mp (by simpa using h2)
    have hpos:0<A.card:=by
      by_contra! h
      have he:A=∅:=card_eq_zero.mp (by omega)
      obtain ⟨j,hj,_⟩:=hdom 0 (by simp [he])
      simp [he] at hj
    have hAI:∀ i∈A,∀ j∈A,¬Q.Adj (r i) (r j):=by
      intro i hi j hj had
      exact Q.isIndepSet_neighborSet_of_triangleFree hm.1 (N x) ((hA i).mp hi) ((hA j).mp hj) had.ne had
    refine ⟨hpos,hRα A hAI,?_,hdom⟩
    intro i j hi hj
    apply Bool.eq_false_iff.mpr
    intro h
    exact hAI i hi j hj ((hbase i j).mpr h)
  have hmL:∀ p∈L,p∈tzTypes k:=by
    intro p hp
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp hp
    exact htype ⟨code x,hcodeLt x⟩ (htypes x)
  have hcount (F:Nat→Bool): (L.filter F).length=((univ:Finset (Fin 7)).filter fun x=>F (code x)=true).card:=by
    unfold L
    rw [List.filter_map,List.length_map,(hp.filter _).length_eq]
    have heq:((univ:Finset (Fin 7)).toList.filter (fun x=>F (code x))).toFinset=univ.filter (fun x=>F (code x)=true):=by ext x;simp
    rw [←heq,List.toFinset_card_of_nodup ((univ:Finset (Fin 7)).nodup_toList.filter _)]
    rfl
  have hcap:tzCap k L=true:=by
    unfold tzCap
    apply List.all_eq_true.mpr
    intro i _
    simp only [decide_eq_true_eq]
    rw [hcount]
    let A:Finset (Fin 7):=univ.filter fun x=>(code x).testBit i.val=true
    let B:Finset (Fin 8):=univ.filter fun j=>tcMask (txBase k) i j=true
    have hpos:1≤A.card:=by
      obtain ⟨z,h1,h2⟩:=tzCommon Q hm (show tzT 0≠r i from by change Sum.inl 0 ≠ Sum.inr (Sum.inr (e.symm i));simp) (hTX 0 (e.symm i))
      rcases z with z|z
      · exact (hTT 0 z h1).elim
      rcases z with z|z
      · exact card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,(hbit z i).mpr h2.symm⟩⟩
      · exact (hTX 0 z h1).elim
    refine ⟨hpos,?_⟩
    have hdj:Disjoint (A.map N) (B.map r):=by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨x,_,rfl⟩:=mem_map.mp hz
      obtain ⟨y,_,hy⟩:=mem_map.mp hz'
      exact hdis x y hy.symm
    have hsub:A.map N∪B.map r⊆Q.neighborFinset (r i):=by
      intro z hz
      rcases mem_union.mp hz with hz|hz
      · obtain ⟨x,hx,rfl⟩:=mem_map.mp hz
        exact (Q.mem_neighborFinset _ _).mpr ((hbit x i).mp (mem_filter.mp hx).2).symm
      · obtain ⟨j,hj,rfl⟩:=mem_map.mp hz
        exact (Q.mem_neighborFinset _ _).mpr ((hbase i j).mpr (mem_filter.mp hj).2)
    have H:=card_le_card hsub
    rw [card_union_of_disjoint hdj,card_map,card_map,card_neighborFinset_eq_degree] at H
    have hd:Q.degree (r i)≤7:=by
      rw [←card_neighborFinset_eq_degree]
      apply hα
      simpa using Q.isIndepSet_neighborSet_of_triangleFree hm.1 (r i)
    exact H.trans hd
  have halpha:tzAlpha k L=true:=by
    unfold tzAlpha
    apply List.all_eq_true.mpr
    intro a ha
    simp only [decide_eq_true_eq]
    rw [hcount]
    let A:=trSet 8 a
    let B:Finset (Fin 7):=univ.filter fun x=>decide (a &&& code x=0)=true
    have hAI:=tzIndSound k a ha
    have hNo (i:Fin 8) (hi:i∈A) (j:Fin 7) (hj:j∈B):¬Q.Adj (N j) (r i):=by
      intro had
      have ha':a.testBit i.val=true:=(mem_filter.mp hi).2
      have hb':(code j).testBit i.val=true:=(hbit j i).mpr had
      have hz:a &&& code j=0:=of_decide_eq_true (mem_filter.mp hj).2
      have H:=congrArg (fun x:Nat=>x.testBit i.val) hz
      simp [Nat.testBit_and,ha',hb'] at H
    have hdj:Disjoint (A.map r) (B.map N):=by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨i,_,rfl⟩:=mem_map.mp hz
      obtain ⟨j,_,he⟩:=mem_map.mp hz'
      exact hdis j i he
    have hI:Q.IsIndepSet ((A.map r∪B.map N:Finset tzV):Set tzV):=by
      intro i hi j hj hne had
      rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
      · obtain ⟨u,hu,rfl⟩:=mem_map.mp hi
        obtain ⟨v,hv,rfl⟩:=mem_map.mp hj
        exact Bool.noConfusion (((hbase u v).mp had).symm.trans (hAI u v hu hv))
      · obtain ⟨u,hu,rfl⟩:=mem_map.mp hi
        obtain ⟨v,hv,rfl⟩:=mem_map.mp hj
        exact hNo u hu v hv had.symm
      · obtain ⟨u,hu,rfl⟩:=mem_map.mp hi
        obtain ⟨v,hv,rfl⟩:=mem_map.mp hj
        exact hNo v hv u hu had
      · obtain ⟨u,_,rfl⟩:=mem_map.mp hi
        obtain ⟨v,_,rfl⟩:=mem_map.mp hj
        exact hNN u v had
    have H:=hα _ hI
    rw [card_union_of_disjoint hdj,card_map,card_map] at H
    exact H
  have hmax:tzMaxR k L=true:=by
    unfold tzMaxR
    simp only [decide_eq_true_eq]
    intro i j hij hno
    have hn:¬Q.Adj (r i) (r j):=fun h=>Bool.noConfusion (((hbase i j).mp h).symm.trans hno)
    obtain ⟨z,h1,h2⟩:=tzCommon Q hm (r.injective.ne hij.ne) hn
    rcases z with z|z
    · exact (hTX z (e.symm i) h1.symm).elim
    rcases z with z|z
    · right
      have hz:z∈l:=hp.mem_iff.mpr (by simp)
      exact ⟨code z,List.mem_map.mpr ⟨z,hz,rfl⟩,(hbit z i).mpr h1.symm,(hbit z j).mpr h2.symm⟩
    · left
      change Q.Adj (tzR (e.symm i)) (tzR z) at h1
      change Q.Adj (tzR (e.symm j)) (tzR z) at h2
      exact ⟨e z,(hbase _ _).mp (by simpa using h1),(hbase _ _).mp (by simpa using h2)⟩
  have hv:tzValid k L=true:=by simp [tzValid,hcap,halpha,hmax]
  let s0:Fin 7↪Fin 7:=⟨fun i=>l[i.val]'(by rw [hl];exact i.isLt),fun i j he=>Fin.ext ((List.Nodup.getElem_inj_iff hnL).mp he)⟩
  let s:Fin 7≃Fin 7:=Equiv.ofBijective s0 (Finite.injective_iff_bijective.mp s0.injective)
  refine ⟨L,hlen,hsort,hmL,hv,s,?_⟩
  intro i j
  have hget:(L[i.val]?.getD 0)=code (s i):=by
    rw [List.getElem?_eq_getElem (by rw [hlen];exact i.isLt)]
    simp [L,s,s0]
    rfl
  rw [hget]
  exact hbit (s i) j

end

section
open Finset SimpleGraph
open scoped Classical BigOperators

set_option maxHeartbeats 2000000 in
theorem tzD7Model (Q:SimpleGraph tzV) (k:Fin 14) (L:List Nat)
    (e:Fin 8≃Fin 8) (s:Fin 7≃Fin 7)
    (hTT:∀ i j:Fin 3,¬Q.Adj (tzT i) (tzT j))
    (hTX:∀ i:Fin 3,∀ j:Fin 8,¬Q.Adj (tzT i) (tzR j))
    (hNN:∀ i j:Fin 7,¬Q.Adj (tzD i) (tzD j))
    (hbase:∀ i j:Fin 8,Q.Adj (tzR (e.symm i)) (tzR (e.symm j))↔tcMask (txBase k) i j=true)
    (hDR:∀ i:Fin 7,∀ j:Fin 8,((L[i.val]?.getD 0).testBit j.val=true↔Q.Adj (tzD (s i)) (tzR (e.symm j))))
    (c:Nat) (hc:tzGood k L c):
    ∃ f:Fin 10↪tzV,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬Q.Adj (f i) (f j):=by
  classical
  let a:Fin 7→Fin 7⊕Fin 8:=fun i=>Sum.inl (s i)
  let b:Fin 8→Fin 7⊕Fin 8:=fun i=>Sum.inr (e.symm i)
  let U:Fin 15↪(Fin 7⊕Fin 8):=⟨Fin.append a b,Fin.append_injective_iff.mpr
    ⟨Sum.inl_injective.comp s.injective,Sum.inr_injective.comp e.symm.injective,fun i j he=>by
      change Sum.inl (s i)=(Sum.inr (e.symm j):Fin 7⊕Fin 8) at he;cases he⟩⟩
  let T:Fin 3↪tzV:=⟨Sum.inl,Sum.inl_injective⟩
  let R:Fin 15↪tzV:=U.trans ⟨Sum.inr,Sum.inr_injective⟩
  let G:Fin 18↪tzV:=⟨Fin.append T R,Fin.append_injective_iff.mpr
    ⟨T.injective,R.injective,fun i j h=>by change Sum.inl i=(Sum.inr (U j):tzV) at h;cases h⟩⟩
  have hGT (i:Fin 3):G (Fin.castAdd 15 i)=tzT i:=by
    change Fin.append T R (Fin.castAdd 15 i)=T i
    exact Fin.append_left _ _ _
  have hGR (i:Fin 15):G (Fin.natAdd 3 i)=R i:=by
    change Fin.append T R (Fin.natAdd 3 i)=R i
    exact Fin.append_right _ _ _
  have hUD (i:Fin 7):U (Fin.castAdd 8 i)=a i:=by
    change Fin.append a b (Fin.castAdd 8 i)=a i
    exact Fin.append_left _ _ _
  have hUR (i:Fin 8):U (Fin.natAdd 7 i)=b i:=by
    change Fin.append a b (Fin.natAdd 7 i)=b i
    exact Fin.append_right _ _ _
  have hGD (i:Fin 7):G (Fin.natAdd 3 (Fin.castAdd 8 i))=tzD (s i):=by
    rw [hGR];change Sum.inr (U (Fin.castAdd 8 i))=_
    rw [hUD];rfl
  have hGQ (i:Fin 8):G (Fin.natAdd 3 (Fin.natAdd 7 i))=tzR (e.symm i):=by
    rw [hGR];change Sum.inr (U (Fin.natAdd 7 i))=_
    rw [hUR];rfl
  have hmodelLT (i j:Fin 18) (hij:i<j) (had:Q.Adj (G i) (G j)):tzEdge k L i j=true:=by
    have hi:i.val<j.val:=hij
    unfold tzEdge
    simp only [min_eq_left hi.le,max_eq_right hi.le]
    by_cases hi3:i.val<3
    · simp only [if_pos hi3,decide_eq_true_eq]
      let a0:Fin 3:=⟨i.val,hi3⟩
      have hie:i=Fin.castAdd 15 a0:=Fin.ext rfl
      by_cases hj3:j.val<3
      · let b0:Fin 3:=⟨j.val,hj3⟩
        have hje:j=Fin.castAdd 15 b0:=Fin.ext rfl
        exact (hTT a0 b0 (by simpa only [hie,hje,hGT] using had)).elim
      · by_cases hj10:j.val<10
        · exact ⟨by omega,hj10⟩
        · let b0:Fin 8:=⟨j.val-10,by omega⟩
          have hje:j=Fin.natAdd 3 (Fin.natAdd 7 b0):=Fin.ext (by dsimp [b0];omega)
          exact (hTX a0 (e.symm b0) (by simpa only [hie,hje,hGT,hGQ] using had)).elim
    · simp only [if_neg hi3]
      by_cases hi10:i.val<10
      · simp only [if_pos hi10]
        let a0:Fin 7:=⟨i.val-3,by omega⟩
        have hie:i=Fin.natAdd 3 (Fin.castAdd 8 a0):=Fin.ext (by dsimp [a0];omega)
        by_cases hj10:j.val<10
        · simp only [if_pos hj10,Bool.false_eq_true]
          let b0:Fin 7:=⟨j.val-3,by omega⟩
          have hje:j=Fin.natAdd 3 (Fin.castAdd 8 b0):=Fin.ext (by dsimp [b0];omega)
          exact hNN (s a0) (s b0) (by simpa only [hie,hje,hGD] using had)
        · simp only [if_neg hj10]
          let b0:Fin 8:=⟨j.val-10,by omega⟩
          have hje:j=Fin.natAdd 3 (Fin.natAdd 7 b0):=Fin.ext (by dsimp [b0];omega)
          exact (hDR a0 b0).mpr (by simpa only [hie,hje,hGD,hGQ] using had)
      · simp only [if_neg hi10]
        let a0:Fin 8:=⟨i.val-10,by omega⟩
        let b0:Fin 8:=⟨j.val-10,by omega⟩
        have hie:i=Fin.natAdd 3 (Fin.natAdd 7 a0):=Fin.ext (by dsimp [a0];omega)
        have hje:j=Fin.natAdd 3 (Fin.natAdd 7 b0):=Fin.ext (by dsimp [b0];omega)
        have h1:Fin.ofNat 8 (i.val-10)=a0:=Fin.ext (Nat.mod_eq_of_lt (by omega))
        have h2:Fin.ofNat 8 (j.val-10)=b0:=Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [h1,h2]
        exact (hbase a0 b0).mp (by simpa only [hie,hje,hGQ] using had)
  have hmodel (i j:Fin 18) (had:Q.Adj (G i) (G j)):tzEdge k L i j=true:=by
    rcases lt_trichotomy i j with h|h|h
    · exact hmodelLT i j h had
    · subst j;exact (Q.irrefl had).elim
    · have hh:=hmodelLT j i h had.symm
      simpa only [tzEdge,min_comm,max_comm] using hh
  refine ⟨(⟨tzMap c,hc.1⟩:Fin 10↪Fin 18).trans G,?_⟩
  intro i j hij hh had
  exact Bool.noConfusion ((hmodel _ _ had).symm.trans (hc.2 i j hij hh))

end

section
open Finset SimpleGraph
open scoped Classical BigOperators

set_option maxHeartbeats 1800000 in
theorem tzD7Actual (Q:SimpleGraph tzV)
    (hm:Maximal (fun D:SimpleGraph tzV=>D.CliqueFree 3) Q)
    (hα:∀ A:Finset tzV,Q.IsIndepSet (A:Set tzV)→A.card≤7)
    (hTT:∀ i j:Fin 3,¬Q.Adj (tzT i) (tzT j))
    (hTN:∀ i:Fin 3,∀ j:Fin 7,Q.Adj (tzT i) (tzD j))
    (hTX:∀ i:Fin 3,∀ j:Fin 8,¬Q.Adj (tzT i) (tzR j))
    (hNN:∀ i j:Fin 7,¬Q.Adj (tzD i) (tzD j))
    (hXα:∀ A:Finset (Fin 8),(∀ i∈A,∀ j∈A,¬Q.Adj (tzR i) (tzR j))→A.card≤4)
    (hNX:∀ i:Fin 7,∀ x:Fin 8,¬Q.Adj (tzD i) (tzR x)→
      ∃ y:Fin 8,Q.Adj (tzD i) (tzR y) ∧ Q.Adj (tzR x) (tzR y)):
    ∃ f:Fin 10↪tzV,∀ i j,i<j→(618970019714747783169716278:Nat).testBit (i.val*10+j.val)=false→¬Q.Adj (f i) (f j):=by
  classical
  let t:Fin 3↪tzV:=⟨tzT,Sum.inl_injective⟩
  let r:Fin 8↪tzV:=⟨tzR,Sum.inr_injective.comp Sum.inr_injective⟩
  have hdis (i:Fin 3) (j:Fin 8):t i≠r j:=by
    intro h
    change Sum.inl i=(Sum.inr (Sum.inr j):tzV) at h
    cases h
  rcases trEightActual Q hm.1 t r hdis hTT hTX hXα with h|⟨k,e,he⟩
  · exact h
  · have hbase (i j:Fin 8):Q.Adj (tzR (e.symm i)) (tzR (e.symm j))↔tcMask (txBase k) i j=true:=by
      have H:=he (e.symm i) (e.symm j)
      rw [e.apply_symm_apply,e.apply_symm_apply] at H
      exact H
    obtain ⟨L,hlen,hs,hmL,hv,s,hDR⟩:=tzData Q hm hα hTT hTN hTX hNN hXα hNX k e hbase (tzTypeComplete k)
    obtain ⟨c,hc⟩:=tzComplete k L hlen hs hmL hv
    exact tzD7Model Q k L e s hTT hTX hNN hbase hDR c hc

end

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3
open OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3
open scoped Classical BigOperators
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro d hd0 hd1
  dsimp only
  intro Q hm hα hTT hTN hTX hNN hXα hNX
  by_cases hd:d≤6
  · exact trSmallD d hd Q hm.1 hTT hTX hXα
  · have he:d=7:=by omega
    subst d
    exact tzD7Actual Q hm hα hTT hTN hTX hNN hXα hNX
