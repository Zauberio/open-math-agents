import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2
/-! Yao weak-to-strong OWF amplification. -/
namespace YaoAmp
open ComplexityTheory Turing StateTransition BitstringEncoding
open Turing.TM2.Stmt
open Polynomial (eval_add eval_mul eval_pow eval_C eval_X eval_one)
open Sum (inl inr)
open TM2 (stepAux)
open Function (update)
open List (ofFn)
abbrev rep := @List.replicate
abbrev rp (n : ℕ) := List.replicate n true
abbrev EvT := @EvalsToInTime
abbrev osI := @Option.some.injEq
abbrev iS_ := @Option.isSome_some
abbrev iN_ := @Option.isSome_none
abbrev gD_ := @Option.getD_some
abbrev mS_ := @Option.map_some
abbrev m0_ := @Option.map_none
abbrev hC_ := @List.head?_cons
abbrev hN_ := @List.head?_nil
abbrev tC_ := @List.tail_cons
abbrev tN_ := @List.tail_nil
abbrev rS_ := @List.replicate_succ
abbrev rZ_ := @List.replicate_zero
abbrev lC_ := @List.length_cons
abbrev lN_ := @List.length_nil
abbrev lA_ := @List.length_append
abbrev lR_ := @List.length_reverse
abbrev lP_ := @List.length_replicate
abbrev aN_ := @List.append_nil
abbrev aA_ := @List.append_assoc
abbrev cA_ := @List.cons_append
abbrev nA_ := @List.nil_append
abbrev rR_ := @List.reverse_reverse
abbrev rN_ := @List.reverse_nil
abbrev rC_ := @List.reverse_cons
abbrev rA_ := @List.reverse_append
abbrev mC_ := @List.map_cons
abbrev mN_ := @List.map_nil
abbrev mA_ := @List.map_append
abbrev nZ_ := @Nat.sub_zero
abbrev cT_ := @cond_true
abbrev cF_ := @cond_false
abbrev bT_ := @beq_self_eq_true
abbrev lDl := @length_delimit
def eMo {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
  (h : EvT f a b m) (hle : m ≤ m') : EvT f a b m' :=
 ⟨h.toEvalsTo,h.steps_le_m.trans hle⟩
def eSt {α : Type*} {f : α → Option α} {a b : α}
  (h : f a=some b) : EvT f a (some b) 1 :=
 ⟨⟨1,by simpa [flip] using h⟩,le_rfl⟩
def eST {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m : ℕ}
  (hstep : f a=some b) (hrest : EvT f b c m) :
  EvT f a c (m+1):=by
 refine ⟨⟨hrest.steps+1,?_⟩,Nat.add_le_add_right hrest.steps_le_m 1⟩
 rw [Function.iterate_succ_apply,show flip bind f (some a)=some b from hstep]
 exact hrest.evals_in_steps
def eAp {α : Type*} {f : α → Option α} {a b : α} {c : Option α}
  {m₁ m₂ : ℕ} (h₁ : EvT f a (some b) m₁) (h₂ : EvT f b c m₂) :
  EvT f a c (m₁ + m₂) :=
 eMo (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)
def eCh {α : Type*} {f : α → Option α} {a b : α} {c : Option α}
  {m₁ m₂ m : ℕ} (h₁ : EvT f a (some b) m₁) (h₂ : EvT f b c m₂)
  (hle : m₁ + m₂ ≤ m) : EvT f a c m :=
 eMo (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)
lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
  p.eval a ≤ p.eval b:=by
 rw [Polynomial.eval_eq_sum,Polynomial.eval_eq_sum,Polynomial.sum_def,Polynomial.sum_def]
 exact Finset.sum_le_sum fun i _=>Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)
def stmtMaxPush {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
  TM2.Stmt Γ Λ σ → ℕ
 | .push _ _ q=>stmtMaxPush q+1
 | .peek _ _ q=>stmtMaxPush q
 | .pop _ _ q=>stmtMaxPush q
 | .load _ q=>stmtMaxPush q
 | .branch _ q₁ q₂ => max (stmtMaxPush q₁) (stmtMaxPush q₂)
 | .goto _=>0
 | .halt=>0
lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
   (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k,List (Γ k)) (k : K) :
   ((stepAux q v S).stk k).length ≤ (S k).length+stmtMaxPush q:=by
 induction q generalizing v S with
 | push k' f q ih =>
   simp only [stepAux,stmtMaxPush]
   have h:=ih v (update S k' (f v::S k'))
   by_cases hk : k=k'
   · subst hk
     simp only [Function.update_self,lC_] at h
     omega
   · simp only [Function.update_of_ne hk] at h
     omega
 | peek k' f q ih =>
   simp only [stepAux,stmtMaxPush]
   exact ih (f v (S k').head?) S
 | pop k' f q ih =>
   simp only [stepAux,stmtMaxPush]
   have h:=ih (f v (S k').head?) (update S k' (S k').tail)
   by_cases hk : k=k'
   · subst hk
     simp only [Function.update_self,List.length_tail] at h
     omega
   · simp only [Function.update_of_ne hk] at h
     exact h
 | load f q ih =>
   simp only [stepAux,stmtMaxPush]
   exact ih (f v) S
 | branch f q₁ q₂ ih₁ ih₂ =>
   simp only [stepAux,stmtMaxPush]
   cases f v
   · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
   · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
 | goto f =>
   simp [stepAux,stmtMaxPush]
 | halt =>
   simp [stepAux,stmtMaxPush]
def maxPushTM (tm : FinTM2) : ℕ :=
 letI:=tm.ΛFin
 Finset.univ.sup (fun l : tm.Λ => stmtMaxPush (tm.m l))
lemma step_stk_length_le (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c=some c') (k : tm.K) :
  (c'.stk k).length ≤ (c.stk k).length+maxPushTM tm:=by
 cases c with
 | mk l v S =>
  cases l with
  | none=>simp [FinTM2.step,TM2.step] at h
  | some l =>
   simp only [FinTM2.step,TM2.step] at h
   injection h with h
   subst h
   have h1:=stepAux_stk_length_le (tm.m l) v S k
   have h2 : stmtMaxPush (tm.m l) ≤ maxPushTM tm:=by
    unfold maxPushTM
    let _:=tm.ΛFin
    exact Finset.le_sup (f:=fun l' : tm.Λ => stmtMaxPush (tm.m l')) (Finset.mem_univ l)
   dsimp only
   omega
lemma iterate_none {α : Type*} (f : α → Option α) (n : ℕ) :
  (flip bind f)^[n] none=none:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [Function.iterate_succ_apply];exact ih
lemma iterate_step_stk_length_le (tm : FinTM2) (steps : ℕ) :
  ∀ {c c' : tm.Cfg},(flip bind tm.step)^[steps] (some c)=some c' →
   ∀ k : tm.K,(c'.stk k).length ≤ (c.stk k).length+maxPushTM tm * steps:=by
 induction steps with
 | zero =>
  intro c c' h k
  simp only [Function.iterate_zero_apply,osI] at h
  subst h
  simp
 | succ n ih =>
  intro c c' h k
  rw [Function.iterate_succ_apply] at h
  cases hs : tm.step c with
  | none =>
   have hnone : flip bind tm.step (some c)=none:=hs
   rw [hnone,iterate_none] at h
   cases h
  | some c1 =>
   have hstep : flip bind tm.step (some c)=some c1:=hs
   rw [hstep] at h
   have h1:=step_stk_length_le tm hs k
   have h2:=ih h k
   have hmul : maxPushTM tm * (n+1)=maxPushTM tm * n+maxPushTM tm:=by ring
   omega
noncomputable def oBP {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
  (M : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
 Polynomial.X+Polynomial.C (maxPushTM M.tm) * M.time
lemma tOL {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
   {f : α → β} (M : TM2ComputableInPolyTime ea eb f) (a : α) :
   (eb (f a)).length ≤ (oBP M).eval (ea a).length:=by
 have h:=M.outputsFun a
 have hlen:=iterate_step_stk_length_le M.tm h.steps h.evals_in_steps M.tm.k₁
 have hout : ((haltList M.tm (List.map M.outputAlphabet.invFun (eb (f a)))).stk M.tm.k₁).length =
     (eb (f a)).length:=by
   simp [haltList]
 have hin_all : ∀ k : M.tm.K,
     ((initList M.tm (List.map M.inputAlphabet.invFun (ea a))).stk k).length ≤ (ea a).length:=by
   intro k
   unfold initList
   dsimp only
   split_ifs with hk
   · subst hk;simp
   · simp
 have hin:=hin_all M.tm.k₁
 rw [hout] at hlen
 have hsteps : h.steps ≤ M.time.eval (ea a).length:=h.steps_le_m
 have hmul : maxPushTM M.tm * h.steps ≤ maxPushTM M.tm * M.time.eval (ea a).length :=
   Nat.mul_le_mul_left _ hsteps
 simp only [oBP,eval_add,eval_X,eval_mul,
   eval_C]
 omega
abbrev sumΓ {Kc Km : Type} (Γc : Kc → Type) (Γm : Km → Type) : Kc ⊕ Km → Type
 | inl k => Γc k
 | inr k => Γm k
def lSt {Kc Km : Type} {Γc : Kc → Type} {Γm : Km → Type}
  {Λh Λm σc σm : Type} (injL : Λm → Λh) (retL : Λh) :
  TM2.Stmt Γm Λm σm → TM2.Stmt (sumΓ Γc Γm) Λh (σc × σm)
 | .push k f q => .push (inr k) (fun s=>f s.2) (lSt injL retL q)
 | .peek k f q => .peek (inr k) (fun s o=>(s.1,f s.2 o)) (lSt injL retL q)
 | .pop k f q => .pop (inr k) (fun s o=>(s.1,f s.2 o)) (lSt injL retL q)
 | .load f q => .load (fun s=>(s.1,f s.2)) (lSt injL retL q)
 | .branch f q₁ q₂ => .branch (fun s=>f s.2) (lSt injL retL q₁) (lSt injL retL q₂)
 | .goto f => .goto (fun s=>injL (f s.2))
 | .halt => .goto (fun _=>retL)
def cS {Kc Km : Type} {Γc : Kc → Type} {Γm : Km → Type}
  (Sc : ∀ k,List (Γc k)) (Sm : ∀ k,List (Γm k)) :
  ∀ k : Kc ⊕ Km,List (sumΓ Γc Γm k)
 | inl k=>Sc k
 | inr k=>Sm k
lemma uCI {Kc Km : Type} [DecidableEq Kc] [DecidableEq Km]
   {Γc : Kc → Type} {Γm : Km → Type}
   (Sc : ∀ k,List (Γc k)) (Sm : ∀ k,List (Γm k)) (k : Kc) (v : List (Γc k)) :
   update (cS Sc Sm) (inl k) v =
     cS (update Sc k v) Sm:=by
 funext x
 cases x with
 | inl kc =>
   by_cases h : kc=k
   · subst h;simp [update,cS]
   · simp [update,cS,h]
 | inr km =>
   simp [update,cS]
lemma uCR {Kc Km : Type} [DecidableEq Kc] [DecidableEq Km]
   {Γc : Kc → Type} {Γm : Km → Type}
   (Sc : ∀ k,List (Γc k)) (Sm : ∀ k,List (Γm k)) (k : Km) (v : List (Γm k)) :
   update (cS Sc Sm) (inr k) v =
     cS Sc (update Sm k v):=by
 funext x
 cases x with
 | inl kc =>
   simp [update,cS]
 | inr km =>
   by_cases h : km=k
   · subst h;simp [update,cS]
   · simp [update,cS,h]
lemma stepAux_liftStmt {Kc Km : Type} [DecidableEq Kc] [DecidableEq Km]
   {Γc : Kc → Type} {Γm : Km → Type} {Λh Λm σc σm : Type}
   (injL : Λm → Λh) (retL : Λh) (q : TM2.Stmt Γm Λm σm)
   (vc : σc) (vm : σm) (Sc : ∀ k,List (Γc k)) (Sm : ∀ k,List (Γm k)) :
   stepAux (lSt injL retL q) (vc,vm) (cS Sc Sm) =
     ⟨some ((stepAux q vm Sm).l.map injL |>.getD retL),
      (vc,(stepAux q vm Sm).var),
      cS Sc (stepAux q vm Sm).stk⟩ := by
 induction q generalizing vm Sm with
 | push k f q ih =>
   simp only [lSt,stepAux,cS]
   rw [uCR]
   exact ih vm (update Sm k (f vm::Sm k))
 | peek k f q ih =>
   simp only [lSt,stepAux,cS]
   exact ih (f vm (Sm k).head?) Sm
 | pop k f q ih =>
   simp only [lSt,stepAux,cS]
   rw [uCR]
   exact ih (f vm (Sm k).head?) (update Sm k (Sm k).tail)
 | load f q ih =>
   simp only [lSt,stepAux]
   exact ih (f vm) Sm
 | branch f q₁ q₂ ih₁ ih₂ =>
   simp only [lSt,stepAux]
   cases hfv : f vm
   · exact ih₂ vm Sm
   · exact ih₁ vm Sm
 | goto f =>
   simp [lSt,stepAux]
 | halt =>
   simp [lSt,stepAux]
def eLS {Kc Km : Type} [DecidableEq Kc] [DecidableEq Km]
  {Γc : Kc → Type} {Γm : Km → Type} {Λh Λm σc σm : Type}
  (hostM : Λh → TM2.Stmt (sumΓ Γc Γm) Λh (σc × σm))
  (subM : Λm → TM2.Stmt Γm Λm σm)
  (injL : Λm → Λh) (retL : Λh)
  (hprog : ∀ l : Λm,hostM (injL l)=lSt injL retL (subM l))
  (vc : σc) (Sc : ∀ k,List (Γc k))
  {l₀ : Λm} {v₀ v_end : σm} {S₀ S_end : ∀ k,List (Γm k)} {m : ℕ}
  (h : EvT (TM2.step subM) ⟨some l₀,v₀,S₀⟩ (some ⟨none,v_end,S_end⟩) m) :
  EvT (TM2.step hostM)
   ⟨some (injL l₀),(vc,v₀),cS Sc S₀⟩
   (some ⟨some retL,(vc,v_end),cS Sc S_end⟩) m:=by
 have hmain : ∀ (steps : ℕ) (l : Λm) (v : σm) (S : ∀ k,List (Γm k)),
   (flip bind (TM2.step subM))^[steps] (some ⟨some l,v,S⟩)=some ⟨none,v_end,S_end⟩ →
   (flip bind (TM2.step hostM))^[steps] (some ⟨some (injL l),(vc,v),cS Sc S⟩) =
    some ⟨some retL,(vc,v_end),cS Sc S_end⟩ := by
  intro steps
  induction steps with
  | zero=>intro l v S heq;simp at heq
  | succ k ih =>
   intro l v S heq
   rw [Function.iterate_succ_apply] at heq ⊢
   have hsub : flip bind (TM2.step subM) (some ⟨some l,v,S⟩) =
     some (stepAux (subM l) v S):=rfl
   rw [hsub] at heq
   have hhost : flip bind (TM2.step hostM) (some ⟨some (injL l),(vc,v),cS Sc S⟩) =
     some (stepAux (lSt injL retL (subM l)) (vc,v) (cS Sc S)):=by
    simp [flip,TM2.step,hprog]
   rw [hhost,stepAux_liftStmt]
   cases hres : stepAux (subM l) v S with
   | mk l' v' S' =>
    rw [hres] at heq
    cases l' with
    | none =>
     cases k with
     | zero =>
      simp only [Function.iterate_zero_apply,osI] at heq ⊢
      injection heq with _ hv hS
      subst hv hS
      rfl
     | succ k' =>
      rw [Function.iterate_succ_apply] at heq
      have : flip bind (TM2.step subM) (some ⟨none,v',S'⟩)=none:=rfl
      rw [this,iterate_none] at heq
      cases heq
    | some l1 =>
     simp only [mS_,gD_]
     exact ih l1 v' S' heq
 exact ⟨⟨h.steps,hmain h.steps l₀ v₀ S₀ h.evals_in_steps⟩,h.steps_le_m⟩
inductive CompLabel (Λ₁ Λ₂ : Type) where
 | run1 (l : Λ₁)
 | rev
 | copy
 | run2 (l : Λ₂)
deriving DecidableEq
def compLabelEquiv (Λ₁ Λ₂ : Type) :
   CompLabel Λ₁ Λ₂ ≃ Λ₁ ⊕ Bool ⊕ Λ₂ where
 toFun
   | .run1 l=>inl l
   | .rev=>inr (inl false)
   | .copy=>inr (inl true)
   | .run2 l=>inr (inr l)
 invFun
   | inl l => .run1 l
   | inr (inl false) => .rev
   | inr (inl true) => .copy
   | inr (inr l) => .run2 l
 left_inv x:=by cases x <;> rfl
 right_inv x:=by
   rcases x with l | b | l
   · rfl
   · cases b <;> rfl
   · rfl
instance {Λ₁ Λ₂ : Type} [Fintype Λ₁] [Fintype Λ₂] : Fintype (CompLabel Λ₁ Λ₂) :=
 Fintype.ofEquiv _ (compLabelEquiv Λ₁ Λ₂).symm
def liftStmt2 {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {βΓ Λ₁ Λ₂ σ₁ σ₂ : Type} :
  TM2.Stmt Γ₂ Λ₂ σ₂ →
  TM2.Stmt (sumΓ (sumΓ (fun _ : Unit => βΓ) Γ₂) Γ₁) (CompLabel Λ₁ Λ₂)
   ((Option βΓ × σ₂) × σ₁)
 | .push k f q => .push (inl (inr k)) (fun s=>f s.1.2) (liftStmt2 q)
 | .peek k f q => .peek (inl (inr k)) (fun s o=>((s.1.1,f s.1.2 o),s.2)) (liftStmt2 q)
 | .pop k f q => .pop (inl (inr k)) (fun s o=>((s.1.1,f s.1.2 o),s.2)) (liftStmt2 q)
 | .load f q => .load (fun s=>((s.1.1,f s.1.2),s.2)) (liftStmt2 q)
 | .branch f q₁ q₂ => .branch (fun s=>f s.1.2) (liftStmt2 q₁) (liftStmt2 q₂)
 | .goto f => .goto (fun s => .run2 (f s.1.2))
 | .halt => .load (fun s=>((none,s.1.2),s.2)) .halt
lemma update_combineStk_inl_inr {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
  {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {βΓ : Type}
  (Su : Unit → List βΓ) (S₂ : ∀ k,List (Γ₂ k)) (S₁ : ∀ k,List (Γ₁ k))
  (k : K₂) (v : List (Γ₂ k)) :
  update (cS (cS Su S₂) S₁) (inl (inr k)) v =
   cS (cS Su (update S₂ k v)) S₁ := by
 rw [uCI,uCR]
lemma stepAux_liftStmt2 {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
  {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {βΓ Λ₁ Λ₂ σ₁ σ₂ : Type}
  (q : TM2.Stmt Γ₂ Λ₂ σ₂) (b : Option βΓ) (v₂ : σ₂) (v₁ : σ₁)
  (Su : Unit → List βΓ) (S₂ : ∀ k,List (Γ₂ k)) (S₁ : ∀ k,List (Γ₁ k)) :
  stepAux (liftStmt2 (Λ₁ := Λ₁) q) ((b,v₂),v₁) (cS (cS Su S₂) S₁) =
   let res:=stepAux q v₂ S₂
   ⟨res.l.map CompLabel.run2,
   ((if res.l.isSome then b else none,res.var),v₁),
   cS (cS Su res.stk) S₁⟩ := by
 induction q generalizing v₂ S₂ with
 | push k f q ih =>
  simp only [liftStmt2,stepAux,cS]
  rw [update_combineStk_inl_inr]
  exact ih v₂ (update S₂ k (f v₂ :: S₂ k))
 | peek k f q ih =>
  simp only [liftStmt2,stepAux,cS]
  exact ih (f v₂ (S₂ k).head?) S₂
 | pop k f q ih =>
  simp only [liftStmt2,stepAux,cS]
  rw [update_combineStk_inl_inr]
  exact ih (f v₂ (S₂ k).head?) (update S₂ k (S₂ k).tail)
 | load f q ih =>
  simp only [liftStmt2,stepAux]
  exact ih (f v₂) S₂
 | branch f q₁ q₂ ih₁ ih₂ =>
  simp only [liftStmt2,stepAux]
  rcases Bool.eq_false_or_eq_true (f v₂) with hfv | hfv <;> simp [hfv,ih₁,ih₂]
 | goto f =>
  simp [liftStmt2,stepAux]
 | halt =>
  simp [liftStmt2,stepAux]
def sSk {K : Type*} [DecidableEq K] {Γ : K → Type*} (k₀ : K) (l : List (Γ k₀)) :
  ∀ k : K,List (Γ k) :=
 fun k=>if h : k=k₀ then h ▸ l else []
lemma update_singleStk_self {K : Type*} [DecidableEq K] {Γ : K → Type*}
   (k₀ : K) (l l' : List (Γ k₀)) :
   update (sSk k₀ l) k₀ l' = sSk k₀ l' := by
 funext k
 by_cases h : k=k₀
 · subst h;simp [update,sSk]
 · simp [update,sSk,h]
lemma singleStk_self {K : Type*} [DecidableEq K] {Γ : K → Type*}
  (k₀ : K) (l : List (Γ k₀)) : sSk k₀ l k₀ = l:=by
 simp [sSk]
lemma singleStk_nil {K : Type*} [DecidableEq K] {Γ : K → Type*} (k₀ : K) :
   sSk (Γ := Γ) k₀ []=fun _=>[]:=by
 funext k
 by_cases h : k=k₀
 · subst h;simp [sSk]
 · simp [sSk,h]
lemma iLS (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
   initList tm l=⟨some tm.main,tm.initialState,
     let _:=tm.kDecidableEq;sSk tm.k₀ l⟩ := by
 unfold initList
 congr 1
 funext k
 let _:=tm.kDecidableEq
 by_cases h : k=tm.k₀
 · subst h;simp [sSk]
 · simp [sSk,h]
lemma hLS (tm : FinTM2) (l : List (tm.Γ tm.k₁)) :
   haltList tm l=⟨none,tm.initialState,
     let _:=tm.kDecidableEq;sSk tm.k₁ l⟩ := by
 unfold haltList
 congr 1
 funext k
 let _:=tm.kDecidableEq
 by_cases h : k=tm.k₁
 · subst h;simp [sSk]
 · simp [sSk,h]
lemma tm2_comp {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
   {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
   {f : α → β} {g : β → γ}
   (hf : TM2ComputableInPolyTime ea eb f)
   (hg : TM2ComputableInPolyTime eb ec g) :
   Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)):=by
 let _ : DecidableEq hf.tm.K:=hf.tm.kDecidableEq
 let _ : DecidableEq hg.tm.K:=hg.tm.kDecidableEq
 let _ : Fintype hf.tm.K:=hf.tm.kFin
 let _ : Fintype hg.tm.K:=hg.tm.kFin
 let _ : Fintype hf.tm.Λ := hf.tm.ΛFin
 let _ : Fintype hg.tm.Λ := hg.tm.ΛFin
 let _ : Fintype hf.tm.σ := hf.tm.σFin
 let _ : Fintype hg.tm.σ := hg.tm.σFin
 let _ : Fintype (hf.tm.Γ hf.tm.k₀):=hf.tm.Γk₀Fin
 let prog : CompLabel hf.tm.Λ hg.tm.Λ →
     TM2.Stmt (sumΓ (sumΓ (fun _ : Unit => βΓ) hg.tm.Γ) hf.tm.Γ) (CompLabel hf.tm.Λ hg.tm.Λ)
       ((Option βΓ × hg.tm.σ) × hf.tm.σ)
   | .run1 l=>lSt CompLabel.run1 CompLabel.rev (hf.tm.m l)
   | .rev =>
     pop (inr hf.tm.k₁) (fun s o=>((o.map hf.outputAlphabet,s.1.2),s.2)) <|
       branch (fun s=>s.1.1.isSome)
         (push (inl (inl ())) (fun s=>s.1.1.getD default)<|goto (fun _ => .rev))
         (goto (fun _ => .copy))
   | .copy =>
     pop (inl (inl ())) (fun s o=>((o,s.1.2),s.2)) <|
       branch (fun s=>s.1.1.isSome)
         (push (inl (inr hg.tm.k₀)) (fun s=>hg.inputAlphabet.invFun (s.1.1.getD default)) <|
           goto (fun _ => .copy))
         (goto (fun _ => .run2 hg.tm.main))
   | .run2 l=>liftStmt2 (hg.tm.m l)
 let Tpoly : Polynomial ℕ :=
   hf.time+Polynomial.C 2 * oBP hf+Polynomial.C 2+hg.time.comp (oBP hf)
 refine ⟨{
   tm:={
     K:=(Unit ⊕ hg.tm.K) ⊕ hf.tm.K
     k₀ := inr hf.tm.k₀
     k₁ := inl (inr hg.tm.k₁)
     Γ := sumΓ (sumΓ (fun _ : Unit => βΓ) hg.tm.Γ) hf.tm.Γ
     Λ := CompLabel hf.tm.Λ hg.tm.Λ
     main := .run1 hf.tm.main
     σ := (Option βΓ × hg.tm.σ) × hf.tm.σ
     initialState:=((none,hg.tm.initialState),hf.tm.initialState)
     m:=prog
   }
   inputAlphabet:=hf.inputAlphabet
   outputAlphabet:=hg.outputAlphabet
   time:=Tpoly
   outputsFun:=fun a=>by
     let sC:=TM2.step prog
     have h1_sub : EvT (TM2.step hf.tm.m)
         ⟨some hf.tm.main,hf.tm.initialState,
           sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun (ea a))⟩
         (some ⟨none,hf.tm.initialState,
           sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun (eb (f a)))⟩)
         (hf.time.eval (ea a).length):=by
       have ho:=hf.outputsFun a
       let st:=ho.steps
       have h : (flip bind hf.tm.step)^[st]
           (some (initList hf.tm (List.map hf.inputAlphabet.invFun (ea a)))) =
           Option.map (haltList hf.tm) (some (List.map hf.outputAlphabet.invFun (eb (f a)))) :=
         ho.evals_in_steps
       rw [iLS,mS_,hLS] at h
       exact ⟨⟨st,h⟩,ho.steps_le_m⟩
     have h1:=eLS prog hf.tm.m CompLabel.run1 CompLabel.rev
       (fun _=>rfl) (none,hg.tm.initialState)
       (cS (fun _ : Unit=>([] : List βΓ)) (fun _=>[])) h1_sub
     have hrev : ∀ (src : List βΓ) (acc : List βΓ) (b : Option βΓ),
         EvT sC
           ⟨some .rev,((b,hg.tm.initialState),hf.tm.initialState),
             cS (cS (fun _=>acc) (fun _=>[]))
               (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun src))⟩
           (some ⟨some .copy,((none,hg.tm.initialState),hf.tm.initialState),
             cS (cS (fun _=>src.reverse++acc) (fun _=>[]))
               (fun _=>[])⟩)
           (src.length+1):=by
       intro src
       induction src with
       | nil =>
         intro acc b
         have hs : sC
             ⟨some .rev,((b,hg.tm.initialState),hf.tm.initialState),
               cS (cS (fun _=>acc) (fun _=>[]))
                 (sSk hf.tm.k₁ [])⟩ =
             some ⟨some .copy,((none,hg.tm.initialState),hf.tm.initialState),
               cS (cS (fun _=>acc) (fun _=>[]))
                 (fun _=>[])⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,singleStk_self,
             hN_,tN_,m0_,iN_,cF_,
             osI]
           congr 1
           rw [uCR,update_singleStk_self,singleStk_nil]
         simpa using eSt hs
       | cons x xs ih =>
         intro acc b
         have hs : sC
             ⟨some .rev,((b,hg.tm.initialState),hf.tm.initialState),
               cS (cS (fun _=>acc) (fun _=>[]))
                 (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun (x::xs)))⟩ =
             some ⟨some .rev,((some x,hg.tm.initialState),hf.tm.initialState),
               cS (cS (fun _=>x::acc) (fun _=>[]))
                 (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun xs))⟩ := by
           have hinv : hf.outputAlphabet (hf.outputAlphabet.invFun x)=x :=
             hf.outputAlphabet.right_inv x
           simp only [sC,TM2.step,prog,stepAux,cS,singleStk_self,
             mC_,hC_,tC_,mS_,
             hinv,iS_,cT_,gD_,
             osI]
           congr 1
           funext k
           rcases k with (u | k2) | k1
           · cases u;simp [cS,update]
           · simp [cS,update]
           · by_cases hk : k1=hf.tm.k₁
             · subst hk;simp [cS,update,sSk]
             · simp [cS,update,sSk,hk]
         have hrest:=ih (x::acc) (some x)
         have hr : (x::xs).reverse++acc=xs.reverse++(x::acc):=by simp
         rw [hr]
         exact eMo (eST hs hrest) (by simp)
     have hcopy : ∀ (src : List βΓ) (acc : List βΓ) (b : Option βΓ),
         EvT sC
           ⟨some .copy,((b,hg.tm.initialState),hf.tm.initialState),
             cS (cS (fun _=>src)
               (sSk hg.tm.k₀ (List.map hg.inputAlphabet.invFun acc))) (fun _=>[])⟩
           (some ⟨some (.run2 hg.tm.main),((none,hg.tm.initialState),hf.tm.initialState),
             cS (cS (fun _=>[])
               (sSk hg.tm.k₀ (List.map hg.inputAlphabet.invFun (src.reverse++acc))))
               (fun _=>[])⟩)
           (src.length+1):=by
       intro src
       induction src with
       | nil =>
         intro acc b
         have hs : sC
             ⟨some .copy,((b,hg.tm.initialState),hf.tm.initialState),
               cS (cS (fun _=>[])
                 (sSk hg.tm.k₀ (List.map hg.inputAlphabet.invFun acc))) (fun _=>[])⟩ =
             some ⟨some (.run2 hg.tm.main),((none,hg.tm.initialState),hf.tm.initialState),
               cS (cS (fun _=>[])
                 (sSk hg.tm.k₀ (List.map hg.inputAlphabet.invFun acc))) (fun _=>[])⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,hN_,
             tN_,iN_,cF_,osI]
           congr 1
           funext x
           rcases x with (u | k2) | k1
           · cases u;simp [cS,update]
           · simp [cS,update]
           · simp [cS,update]
         simpa using eSt hs
       | cons x xs ih =>
         intro acc b
         have hs : sC
             ⟨some .copy,((b,hg.tm.initialState),hf.tm.initialState),
               cS (cS (fun _=>x::xs)
                 (sSk hg.tm.k₀ (List.map hg.inputAlphabet.invFun acc))) (fun _=>[])⟩ =
             some ⟨some .copy,((some x,hg.tm.initialState),hf.tm.initialState),
               cS (cS (fun _=>xs)
                 (sSk hg.tm.k₀ (List.map hg.inputAlphabet.invFun (x::acc)))) (fun _=>[])⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,hC_,
             tC_,iS_,cT_,gD_,
             osI]
           congr 1
           funext k
           rcases k with (u | k2) | k1
           · cases u;simp [cS,update]
           · by_cases hk : k2=hg.tm.k₀
             · subst hk;simp [cS,update,sSk]
             · simp [cS,update,sSk,hk]
           · simp [cS,update]
         have hrest:=ih (x::acc) (some x)
         have hr : (x::xs).reverse++acc=xs.reverse++(x::acc):=by simp
         rw [hr]
         exact eMo (eST hs hrest) (by simp)
     have h2_sub:=hg.outputsFun (f a)
     have h2 : EvT sC
         ⟨some (.run2 hg.tm.main),((none,hg.tm.initialState),hf.tm.initialState),
           cS (cS (fun _=>[])
             (sSk hg.tm.k₀ (List.map hg.inputAlphabet.invFun (eb (f a)))))
             (fun _=>[])⟩
         (some ⟨none,((none,hg.tm.initialState),hf.tm.initialState),
           cS (cS (fun _=>[])
             (sSk hg.tm.k₁ (List.map hg.outputAlphabet.invFun (ec (g (f a))))))
             (fun _=>[])⟩)
         (hg.time.eval (eb (f a)).length):=by
       have hmain : ∀ (steps : ℕ) (l : hg.tm.Λ) (v : hg.tm.σ) (S : ∀ k,List (hg.tm.Γ k)),
           (flip bind (TM2.step hg.tm.m))^[steps] (some ⟨some l,v,S⟩) =
             some ⟨none,hg.tm.initialState,
               sSk hg.tm.k₁ (List.map hg.outputAlphabet.invFun (ec (g (f a))))⟩ →
           (flip bind sC)^[steps]
             (some ⟨some (.run2 l),((none,v),hf.tm.initialState),
               cS (cS (fun _=>[]) S) (fun _=>[])⟩) =
             some ⟨none,((none,hg.tm.initialState),hf.tm.initialState),
               cS (cS (fun _=>[])
                 (sSk hg.tm.k₁ (List.map hg.outputAlphabet.invFun (ec (g (f a))))))
                 (fun _=>[])⟩ := by
         intro steps
         induction steps with
         | zero=>intro l v S heq;simp at heq
         | succ k ih =>
           intro l v S heq
           rw [Function.iterate_succ_apply] at heq ⊢
           have hs2 : flip bind (TM2.step hg.tm.m) (some ⟨some l,v,S⟩) =
               some (stepAux (hg.tm.m l) v S):=rfl
           rw [hs2] at heq
           have hsc : flip bind sC
               (some ⟨some (.run2 l),((none,v),hf.tm.initialState),
                 cS (cS (fun _=>[]) S) (fun _=>[])⟩) =
               some (stepAux (liftStmt2 (Λ₁ := hf.tm.Λ) (hg.tm.m l))
                 ((none,v),hf.tm.initialState)
                 (cS (cS (fun _=>[]) S) (fun _=>[]))):=rfl
           rw [hsc,stepAux_liftStmt2]
           cases hres : stepAux (hg.tm.m l) v S with
           | mk l' v' S' =>
             rw [hres] at heq
             cases l' with
             | none =>
               cases k with
               | zero =>
                 simp only [Function.iterate_zero_apply,osI] at heq ⊢
                 injection heq with _ hv hS
                 subst hv hS
                 rfl
               | succ k' =>
                 rw [Function.iterate_succ_apply] at heq
                 have : flip bind (TM2.step hg.tm.m) (some ⟨none,v',S'⟩)=none:=rfl
                 rw [this,iterate_none] at heq
                 cases heq
             | some l1 =>
               simp only [mS_,iS_,↓reduceIte]
               exact ih l1 v' S' heq
       let st2:=h2_sub.steps
       have h2e : (flip bind hg.tm.step)^[st2]
           (some (initList hg.tm (List.map hg.inputAlphabet.invFun (eb (f a))))) =
           Option.map (haltList hg.tm) (some (List.map hg.outputAlphabet.invFun (ec (g (f a))))) :=
         h2_sub.evals_in_steps
       rw [iLS,mS_,hLS] at h2e
       exact ⟨⟨st2,hmain st2 hg.tm.main hg.tm.initialState _ h2e⟩,
         h2_sub.steps_le_m⟩
     have hr:=hrev (eb (f a)) [] none
     simp only [aN_] at hr
     have hc:=hcopy (eb (f a)).reverse [] none
     simp only [rR_,aN_,lR_,mN_,singleStk_nil] at hc
     have hlen_f:=tOL hf a
     have hhg_mono : hg.time.eval (eb (f a)).length ≤
         (hg.time.comp (oBP hf)).eval (ea a).length:=by
       rw [Polynomial.eval_comp]
       exact poly_eval_mono hg.time hlen_f
     have hT : Tpoly.eval (ea a).length =
         hf.time.eval (ea a).length+2 * (oBP hf).eval (ea a).length+2 +
           (hg.time.comp (oBP hf)).eval (ea a).length:=by
       simp [Tpoly]
     have hall:=eCh (m:=Tpoly.eval (ea a).length)
       (eAp (eAp h1 hr) hc) h2 (by omega)
     refine ⟨⟨hall.steps,?_⟩,hall.steps_le_m⟩
     have hinit : initList {
           K:=(Unit ⊕ hg.tm.K) ⊕ hf.tm.K
           k₀ := inr hf.tm.k₀
           k₁ := inl (inr hg.tm.k₁)
           Γ := sumΓ (sumΓ (fun _ : Unit => βΓ) hg.tm.Γ) hf.tm.Γ
           Λ := CompLabel hf.tm.Λ hg.tm.Λ
           main := .run1 hf.tm.main
           σ := (Option βΓ × hg.tm.σ) × hf.tm.σ
           initialState:=((none,hg.tm.initialState),hf.tm.initialState)
           m:=prog
         } (List.map hf.inputAlphabet.invFun (ea a)) =
         ⟨some (.run1 hf.tm.main),((none,hg.tm.initialState),hf.tm.initialState),
           cS (cS (fun _=>[]) (fun _=>[]))
             (sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun (ea a)))⟩ := by
       unfold initList
       congr 1
       funext x
       rcases x with (u | k2) | k1
       · simp [cS]
       · simp [cS]
       · by_cases h : k1=hf.tm.k₀
         · subst h;simp [cS,sSk]
         · simp [cS,sSk,h]
     have hhalt : Option.map (haltList {
           K:=(Unit ⊕ hg.tm.K) ⊕ hf.tm.K
           k₀ := inr hf.tm.k₀
           k₁ := inl (inr hg.tm.k₁)
           Γ := sumΓ (sumΓ (fun _ : Unit => βΓ) hg.tm.Γ) hf.tm.Γ
           Λ := CompLabel hf.tm.Λ hg.tm.Λ
           main := .run1 hf.tm.main
           σ := (Option βΓ × hg.tm.σ) × hf.tm.σ
           initialState:=((none,hg.tm.initialState),hf.tm.initialState)
           m:=prog
         }) (some (List.map hg.outputAlphabet.invFun (ec (g (f a))))) =
         some ⟨none,((none,hg.tm.initialState),hf.tm.initialState),
           cS (cS (fun _=>[])
             (sSk hg.tm.k₁ (List.map hg.outputAlphabet.invFun (ec (g (f a))))))
             (fun _=>[])⟩ := by
       simp only [mS_]
       congr 1
       unfold haltList
       congr 1
       funext x
       rcases x with (u | k2) | k1
       · simp [cS]
       · by_cases h : k2=hg.tm.k₁
         · subst h;simp [cS,sSk]
         · simp [cS,sSk,h]
       · simp [cS]
     exact Eq.trans (congrArg (fun c=>(flip bind sC)^[hall.steps] (some c)) hinit)
       (Eq.trans hall.evals_in_steps hhalt.symm)
 }⟩
def yaoEnc (p : ℕ × List Bool × List Bool) : List (Option Bool) :=
 rep p.1 (some true)++[none]++p.2.1.map some++[none]++p.2.2.map some
def encB (xs : List (List Bool)) : List Bool :=
 (xs.map delimit).flatten
lemma encodeBlocks_injective : Function.Injective encB:=by
 intro xs ys h
 have h1:=congrArg undelimitBlocks h
 rw [encB,encB,undelimitBlocks_flatten_delimit,undelimitBlocks_flatten_delimit] at h1
 exact Option.some.inj h1
lemma dRC (b : Bool) (l : List Bool) :
  (delimit (b::l)).reverse=(delimit l).reverse++[b,true]:=by
 simp [delimit]
def spB : ℕ → ℕ → List Bool → List (List Bool)
 | 0,_,_=>[]
 | t+1,ℓ,z=>z.take ℓ :: spB t ℓ (z.drop ℓ)
lemma splitBlocks_length (t ℓ : ℕ) (z : List Bool) :
  (spB t ℓ z).length=t:=by
 induction t generalizing z with
 | zero=>rfl
 | succ t ih=>simp [spB,ih]
lemma splitBlocks_getElem (t ℓ : ℕ) (z : List Bool) (i : ℕ) (hi : i < t) :
  (spB t ℓ z)[i]'(by rw [splitBlocks_length];exact hi)=(z.drop (i * ℓ)).take ℓ := by
 induction t generalizing z i with
 | zero=>omega
 | succ t ih =>
  cases i with
  | zero=>simp [spB]
  | succ j =>
   simp only [spB,List.getElem_cons_succ]
   rw [ih (z.drop ℓ) j (by omega),List.drop_drop]
   congr 2
   ring
lemma splitBlocks_take (t ℓ : ℕ) (z : List Bool) :
  spB t ℓ (z.take (t * ℓ))=spB t ℓ z:=by
 induction t generalizing z with
 | zero=>rfl
 | succ t ih =>
  simp only [spB,List.take_take]
  have hmin : min ℓ ((t+1) * ℓ) = ℓ := by
   have : ℓ ≤ (t+1) * ℓ := Nat.le_mul_of_pos_left ℓ (Nat.succ_pos t)
   omega
  rw [hmin,List.drop_take]
  have hsub : (t+1) * ℓ - ℓ = t * ℓ := by
   rw [Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel]
  rw [hsub,ih]
def ellAux (d n : ℕ) : ℕ → ℕ → ℕ
 | 0,k=>k
 | fuel+1,k=>if (k+1) ^ d ≤ n then ellAux d n fuel (k+1) else k
def ell (c n : ℕ) : ℕ := ellAux (c+2) n (n+1) 0
lemma ellAux_spec (d n : ℕ) (hd : 1 ≤ d) :
   ∀ (fuel k : ℕ),k ^ d ≤ n → n+1 ≤ k+fuel →
     (ellAux d n fuel k) ^ d ≤ n ∧ n < (ellAux d n fuel k+1) ^ d:=by
 intro fuel
 induction fuel with
 | zero =>
   intro k hk hkn
   have hpow : k ≤ k ^ d:=Nat.le_self_pow (by omega) k
   omega
 | succ fuel ih =>
   intro k hk hkn
   unfold ellAux
   split_ifs with h
   · exact ih (k+1) h (by omega)
   · exact ⟨hk,by omega⟩
lemma ell_spec (c n : ℕ) :
  (ell c n) ^ (c+2) ≤ n ∧ n < (ell c n+1) ^ (c+2):=by
 refine ellAux_spec (c+2) n (by omega) (n+1) 0 ?_ (by omega)
 simp
lemma ell_le (c n : ℕ) : ell c n ≤ n:=by
 have h1:=(ell_spec c n).1
 have h2 : ell c n ≤ (ell c n) ^ (c+2):=Nat.le_self_pow (by omega) (ell c n)
 omega
lemma ell_eq_of_spec (c n k : ℕ) (h1 : k ^ (c+2) ≤ n) (h2 : n < (k+1) ^ (c+2)) :
   ell c n=k:=by
 have ⟨hl1,hl2⟩ := ell_spec c n
 by_contra hne
 rcases lt_or_gt_of_ne hne with hlt | hgt
 · have hle : ell c n+1 ≤ k:=hlt
   have hp : (ell c n+1) ^ (c+2) ≤ k ^ (c+2):=Nat.pow_le_pow_left hle (c+2)
   omega
 · have hle : k+1 ≤ ell c n:=hgt
   have hp : (k+1) ^ (c+2) ≤ (ell c n) ^ (c+2):=Nat.pow_le_pow_left hle (c+2)
   omega
lemma ell_succ_pow_le (c n : ℕ) :
  (ell c n+1) ^ (c+2) ≤ 2 ^ (c+2) * n+1:=by
 have h1:=(ell_spec c n).1
 cases h : ell c n with
 | zero=>simp
 | succ m =>
  have h2 : m+1+1 ≤ 2 * (m+1):=by omega
  have h3 : (m+1+1) ^ (c+2) ≤ (2 * (m+1)) ^ (c+2):=Nat.pow_le_pow_left h2 _
  rw [mul_pow] at h3
  rw [h] at h1
  have h4 : 2 ^ (c+2) * (m+1) ^ (c+2) ≤ 2 ^ (c+2) * n:=Nat.mul_le_mul_left _ h1
  omega
def blkCount (c n : ℕ) : ℕ := (ell c n) ^ (c+1)
lemma blkCount_mul_ell (c n : ℕ) : blkCount c n * ell c n=(ell c n) ^ (c+2):=by
 simp [blkCount,pow_succ]
lemma blkCount_mul_ell_le (c n : ℕ) : blkCount c n * ell c n ≤ n:=by
 rw [blkCount_mul_ell]
 exact (ell_spec c n).1
lemma blkCount_le (c n : ℕ) : blkCount c n ≤ n:=by
 cases h : ell c n with
 | zero=>simp [blkCount,h]
 | succ m =>
  have hle:=blkCount_mul_ell_le c n
  have hpos : 1 ≤ ell c n:=by omega
  calc blkCount c n=blkCount c n * 1:=(Nat.mul_one _).symm
   _ ≤ blkCount c n * ell c n:=Nat.mul_le_mul_left _ hpos
   _ ≤ n:=hle
def yaoG (c : ℕ) (f : List Bool → List Bool) (z : List Bool) : List Bool :=
 encB ((spB (blkCount c z.length) (ell c z.length) z).map f)
lemma yaoG_eq_imp (c : ℕ) (f : List Bool → List Bool) (z' z : List Bool)
   (heq : yaoG c f z' = yaoG c f z) :
   ell c z'.length=ell c z.length ∧
   blkCount c z'.length=blkCount c z.length ∧
   ∀ i < blkCount c z.length,
     f ((z'.drop (i * ell c z.length)).take (ell c z.length)) =
     f ((z.drop (i * ell c z.length)).take (ell c z.length)):=by
 have hmap : (spB (blkCount c z'.length) (ell c z'.length) z').map f =
     (spB (blkCount c z.length) (ell c z.length) z).map f :=
   encodeBlocks_injective heq
 have hlen : blkCount c z'.length=blkCount c z.length:=by
   have:=congrArg List.length hmap
   simpa [splitBlocks_length] using this
 have hell : ell c z'.length=ell c z.length:=by
   by_contra hne
   rcases lt_or_gt_of_ne hne with hlt | hgt
   · have : (ell c z'.length) ^ (c+1) < (ell c z.length) ^ (c+1) :=
       Nat.pow_lt_pow_left hlt (Nat.succ_ne_zero c)
     exact absurd hlen (ne_of_lt this)
   · have : (ell c z.length) ^ (c+1) < (ell c z'.length) ^ (c+1) :=
       Nat.pow_lt_pow_left hgt (Nat.succ_ne_zero c)
     exact absurd hlen.symm (ne_of_lt this)
 refine ⟨hell,hlen,fun i hi => ?_⟩
 have h1 : ((spB (blkCount c z'.length) (ell c z'.length) z').map f)[i]'(by
     simp [splitBlocks_length,hlen,hi]) =
   ((spB (blkCount c z.length) (ell c z.length) z).map f)[i]'(by
     simp [splitBlocks_length,hi]):=by
   simp [hmap]
 simp only [List.getElem_map] at h1
 rw [splitBlocks_getElem _ _ _ _ (by omega),splitBlocks_getElem _ _ _ _ hi,hell] at h1
 exact h1
lemma yaoG_depends_prefix (c : ℕ) (f : List Bool → List Bool) (z' z : List Bool)
  (hlen : z'.length=z.length)
  (hpref : z'.take (blkCount c z.length * ell c z.length) =
   z.take (blkCount c z.length * ell c z.length)) :
  yaoG c f z' = yaoG c f z:=by
 unfold yaoG
 rw [hlen,← splitBlocks_take (blkCount c z.length) (ell c z.length) z',
  ← splitBlocks_take (blkCount c z.length) (ell c z.length) z,hpref]
def splitForG (c : ℕ) (z : List Bool) : List Bool :=
 encB (spB (blkCount c z.length) (ell c z.length) z)
def scB : List Bool → List Bool → Option (List Bool × List Bool)
 | acc,false::rest=>some (acc.reverse,rest)
 | acc,true::b::rest=>scB (b::acc) rest
 | _,_=>none
lemma scBD (acc x rest : List Bool) :
  scB acc (delimit x++rest)=some (acc.reverse++x,rest):=by
 induction x generalizing acc with
 | nil=>simp [delimit,scB]
 | cons b xs ih =>
  simp only [delimit,cA_,scB]
  rw [ih (b::acc)]
  simp
lemma scBL {acc s blk rest : List Bool}
  (h : scB acc s=some (blk,rest)) :
  s.length=2 * (blk.length - acc.length)+1+rest.length ∧ acc.length ≤ blk.length:=by
 induction hn : s.length using Nat.strongRecOn generalizing s acc with
 | ind n ih =>
  subst hn
  cases s with
  | nil=>simp [scB] at h
  | cons a t =>
   cases a with
   | false =>
    simp only [scB,osI,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp;omega
   | true =>
    cases t with
    | nil=>simp [scB] at h
    | cons b rest' =>
     simp only [scB] at h
     have ⟨h1,h2⟩ := ih rest'.length (by simp) (s:=rest') (acc:=b::acc) h rfl
     simp only [lC_] at h1 h2 ⊢
     omega
def mapBlocksAux (f : List Bool → List Bool) : ℕ → List Bool → List Bool
 | 0,_=>[]
 | fuel+1,s =>
  match scB [] s with
  | some (blk,rest)=>delimit (f blk)++mapBlocksAux f fuel rest
  | none=>[]
lemma mapBlocksAux_eq_of_ge (f : List Bool → List Bool) :
  ∀ (s : List Bool) (fuel₁ fuel₂ : ℕ),s.length ≤ fuel₁ → s.length ≤ fuel₂ →
   mapBlocksAux f fuel₁ s=mapBlocksAux f fuel₂ s:=by
 intro s
 induction hn : s.length using Nat.strongRecOn generalizing s with
 | ind n ih =>
  intro fuel₁ fuel₂ h1 h2
  cases hsc : scB [] s with
  | none =>
   cases fuel₁ with
   | zero =>
    cases fuel₂ with
    | zero=>rfl
    | succ f₂ => simp [mapBlocksAux,hsc]
   | succ f₁ =>
    cases fuel₂ with
    | zero=>simp [mapBlocksAux,hsc]
    | succ f₂ => simp [mapBlocksAux,hsc]
  | some p =>
   rcases p with ⟨blk,rest⟩
   have ⟨hlen,_⟩ := scBL hsc
   simp only [lN_,nZ_] at hlen
   have hpos : 0 < s.length:=by omega
   cases fuel₁ with
   | zero=>omega
   | succ f₁ =>
    cases fuel₂ with
    | zero=>omega
    | succ f₂ =>
     simp only [mapBlocksAux,hsc]
     congr 1
     exact ih rest.length (by omega) rest rfl f₁ f₂ (by omega) (by omega)
def mapBlocks (f : List Bool → List Bool) (s : List Bool) : List Bool :=
 mapBlocksAux f s.length s
lemma mapBlocks_encodeBlocks (f : List Bool → List Bool) (bs : List (List Bool)) :
   mapBlocks f (encB bs)=encB (bs.map f):=by
 induction bs with
 | nil=>rfl
 | cons b rest ih =>
   unfold mapBlocks
   have hsc : scB [] (encB (b::rest))=some (b,encB rest):=by
     simpa [encB] using scBD [] b (encB rest)
   have hlen : (encB (b::rest)).length=2 * b.length+1+(encB rest).length:=by
     simp [encB]
   have hfuel : ∃ m,(encB (b::rest)).length=m+1:=⟨2 * b.length+(encB rest).length,by omega⟩
   rcases hfuel with ⟨m,hm⟩
   rw [hm,mapBlocksAux,hsc]
   dsimp only
   have heq:=mapBlocksAux_eq_of_ge f (encB rest) m (encB rest).length (by omega) le_rfl
   rw [heq]
   simpa [encB,mapBlocks] using congrArg (delimit (f b) ++ ·) ih
lemma yaoG_eq_comp (c : ℕ) (f : List Bool → List Bool) :
  yaoG c f=mapBlocks f ∘ splitForG c:=by
 funext z
 simp [Function.comp,yaoG,splitForG,mapBlocks_encodeBlocks]
inductive ML_
 | readTag
 | revToF
 | encOut
 | drainCur
 | revOut
deriving DecidableEq
def mapLabelEquiv : ML_ ≃ Fin 5 where
 toFun
  | .readTag=>0
  | .revToF=>1
  | .encOut=>2
  | .drainCur=>3
  | .revOut=>4
 invFun
  | ⟨0,_⟩ => .readTag
  | ⟨1,_⟩ => .revToF
  | ⟨2,_⟩ => .encOut
  | ⟨3,_⟩ => .drainCur
  | ⟨4,_⟩ => .revOut
 left_inv x:=by cases x <;> rfl
 right_inv x:=by fin_cases x <;> rfl
instance : Fintype ML_:=Fintype.ofEquiv (Fin 5) mapLabelEquiv.symm
structure MS_ where
 inp : List Bool
 cR_ : List Bool
 oR_ : List Bool
 out : List Bool
def MS_.k_ (st : MS_) : Fin 4 → List Bool
 | ⟨0,_⟩ => st.inp
 | ⟨1,_⟩ => st.cR_
 | ⟨2,_⟩ => st.oR_
 | ⟨3,_⟩ => st.out
lemma MS_.update_0 (st : MS_) (v : List Bool) :
  update st.k_ 0 v={ st with inp:=v }.k_:=by
 funext k;fin_cases k <;> rfl
lemma MS_.update_1 (st : MS_) (v : List Bool) :
  update st.k_ 1 v={ st with cR_:=v }.k_:=by
 funext k;fin_cases k <;> rfl
lemma MS_.update_2 (st : MS_) (v : List Bool) :
  update st.k_ 2 v={ st with oR_:=v }.k_:=by
 funext k;fin_cases k <;> rfl
lemma MS_.update_3 (st : MS_) (v : List Bool) :
  update st.k_ 3 v={ st with out:=v }.k_:=by
 funext k;fin_cases k <;> rfl
lemma tm2_mapBlocks {f : List Bool → List Bool}
  (hf : TM2ComputableInPolyTime id id f) :
  Nonempty (TM2ComputableInPolyTime id id (mapBlocks f)):=by
 let qI0:=hf.tm.initialState
 let _ : DecidableEq hf.tm.K:=hf.tm.kDecidableEq
 let _ : Fintype hf.tm.K:=hf.tm.kFin
 let _ : Fintype hf.tm.Λ := hf.tm.ΛFin
 let _ : Fintype hf.tm.σ := hf.tm.σFin
 let _ : Fintype (hf.tm.Γ hf.tm.k₀):=hf.tm.Γk₀Fin
 let prog : ML_ ⊕ hf.tm.Λ →
   TM2.Stmt (sumΓ (fun _ : Fin 4=>Bool) hf.tm.Γ) (ML_ ⊕ hf.tm.Λ) (Option Bool × hf.tm.σ)
  | inl .readTag =>
   pop (inl 0) (fun s o=>(o,s.2)) <|
    branch (fun s=>s.1 == some true)
     (pop (inl 0) (fun s o=>(o,s.2)) <|
      branch (fun s=>s.1.isSome)
       (push (inl 1) (fun s=>s.1.getD false)<|goto (fun _=>inl .readTag))
       (goto (fun _=>inl .drainCur)))
     (branch (fun s=>s.1 == some false)
      (goto (fun _=>inl .revToF))
      (goto (fun _=>inl .drainCur)))
  | inl .revToF =>
   pop (inl 1) (fun s o=>(o,s.2)) <|
    branch (fun s=>s.1.isSome)
     (push (inr hf.tm.k₀) (fun s=>hf.inputAlphabet.invFun (s.1.getD false)) <|
      goto (fun _=>inl .revToF))
     (goto (fun _=>inr hf.tm.main))
  | inl .encOut =>
   pop (inr hf.tm.k₁) (fun s o=>(o.map hf.outputAlphabet,s.2)) <|
    branch (fun s=>s.1.isSome)
     (push (inl 2) (fun _=>true) <|
      push (inl 2) (fun s=>s.1.getD false) <|
       goto (fun _=>inl .encOut))
     (push (inl 2) (fun _=>false)<|goto (fun _=>inl .readTag))
  | inl .drainCur =>
   pop (inl 1) (fun s o=>(o,s.2)) <|
    branch (fun s=>s.1.isSome)
     (goto (fun _=>inl .drainCur))
     (goto (fun _=>inl .revOut))
  | inl .revOut =>
   pop (inl 2) (fun s o=>(o,s.2)) <|
    branch (fun s=>s.1.isSome)
     (push (inl 3) (fun s=>s.1.getD false)<|goto (fun _=>inl .revOut))
     (load (fun s=>(none,s.2)) halt)
  | inr l=>lSt inr (inl .encOut) (hf.tm.m l)
 let Tpoly : Polynomial ℕ :=
  Polynomial.X * (hf.time+Polynomial.C 3 * oBP hf+Polynomial.C 4)+Polynomial.C 3
 refine ⟨{
  tm:={
   K:=Fin 4 ⊕ hf.tm.K
   k₀ := inl 0
   k₁ := inl 3
   Γ := sumΓ (fun _ : Fin 4=>Bool) hf.tm.Γ
   Λ := ML_ ⊕ hf.tm.Λ
   main:=inl .readTag
   σ := Option Bool × hf.tm.σ
   initialState:=(none,qI0)
   m:=prog
  }
  inputAlphabet:=Equiv.refl Bool
  outputAlphabet:=Equiv.refl Bool
  time:=Tpoly
  outputsFun:=fun s0=>by
   let stepM:=TM2.step prog
   let nSb : ∀ k : hf.tm.K,List (hf.tm.Γ k):=fun _=>[]
   have hdrain : ∀ (inp cur oR_ out : List Bool) (b : Option Bool),
     EvT stepM
      ⟨some (inl .drainCur),(b,qI0),
       cS (MS_.mk inp cur oR_ out).k_ nSb⟩
      (some ⟨some (inl .revOut),(none,qI0),
       cS (MS_.mk inp [] oR_ out).k_ nSb⟩)
      (cur.length+1):=by
    intro inp cur
    induction cur with
    | nil =>
     intro oR_ out b
     have hs : stepM
       ⟨some (inl .drainCur),(b,qI0),
        cS (MS_.mk inp [] oR_ out).k_ nSb⟩ =
       some ⟨some (inl .revOut),(none,qI0),
        cS (MS_.mk inp [] oR_ out).k_ nSb⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,MS_.k_,
       hN_,tN_,iN_,cF_,osI]
      congr 1;rw [uCI,MS_.update_1]
     simpa using eSt hs
    | cons x xs ih =>
     intro oR_ out b
     have hs : stepM
       ⟨some (inl .drainCur),(b,qI0),
        cS (MS_.mk inp (x::xs) oR_ out).k_ nSb⟩ =
       some ⟨some (inl .drainCur),(some x,qI0),
        cS (MS_.mk inp xs oR_ out).k_ nSb⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,MS_.k_,
       hC_,tC_,iS_,cT_,osI]
      congr 1;rw [uCI,MS_.update_1]
     exact eMo (eST hs (ih oR_ out (some x))) (by simp)
   have hrevOut : ∀ (oR_ acc : List Bool) (b : Option Bool),
     EvT stepM
      ⟨some (inl .revOut),(b,qI0),
       cS (MS_.mk [] [] oR_ acc).k_ nSb⟩
      (some ⟨none,(none,qI0),
       cS (MS_.mk [] [] [] (oR_.reverse++acc)).k_ nSb⟩)
      (oR_.length+1):=by
    intro oR_
    induction oR_ with
    | nil =>
     intro acc b
     have hs : stepM
       ⟨some (inl .revOut),(b,qI0),
        cS (MS_.mk [] [] [] acc).k_ nSb⟩ =
       some ⟨none,(none,qI0),
        cS (MS_.mk [] [] [] acc).k_ nSb⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,MS_.k_,
       hN_,tN_,iN_,cF_,osI]
      congr 1;rw [uCI,MS_.update_2]
     simpa using eSt hs
    | cons x xs ih =>
     intro acc b
     have hs : stepM
       ⟨some (inl .revOut),(b,qI0),
        cS (MS_.mk [] [] (x::xs) acc).k_ nSb⟩ =
       some ⟨some (inl .revOut),(some x,qI0),
        cS (MS_.mk [] [] xs (x::acc)).k_ nSb⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,MS_.k_,
       hC_,tC_,iS_,cT_,gD_,
       osI]
      congr 1
      rw [uCI,MS_.update_2,uCI,
       MS_.update_3]
      rfl
     have hr : (x::xs).reverse++acc=xs.reverse++(x::acc):=by simp
     rw [hr]
     exact eMo (eST hs (ih (x::acc) (some x))) (by simp)
   have hrevF : ∀ (inp cur oR_ acc : List Bool) (b : Option Bool),
     EvT stepM
      ⟨some (inl .revToF),(b,qI0),
       cS (MS_.mk inp cur oR_ []).k_
        (sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun acc))⟩
      (some ⟨some (inr hf.tm.main),(none,qI0),
       cS (MS_.mk inp [] oR_ []).k_
        (sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun (cur.reverse++acc)))⟩)
      (cur.length+1):=by
    intro inp cur
    induction cur with
    | nil =>
     intro oR_ acc b
     have hs : stepM
       ⟨some (inl .revToF),(b,qI0),
        cS (MS_.mk inp [] oR_ []).k_
         (sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun acc))⟩ =
       some ⟨some (inr hf.tm.main),(none,qI0),
        cS (MS_.mk inp [] oR_ []).k_
         (sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun acc))⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,MS_.k_,
       hN_,tN_,iN_,cF_,osI]
      congr 1;rw [uCI,MS_.update_1]
     simpa using eSt hs
    | cons x xs ih =>
     intro oR_ acc b
     have hs : stepM
       ⟨some (inl .revToF),(b,qI0),
        cS (MS_.mk inp (x::xs) oR_ []).k_
         (sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun acc))⟩ =
       some ⟨some (inl .revToF),(some x,qI0),
        cS (MS_.mk inp xs oR_ []).k_
         (sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun (x::acc)))⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,MS_.k_,
       hC_,tC_,iS_,cT_,gD_,
       osI]
      congr 1
      rw [uCI,MS_.update_1,uCR]
      simp only [mC_,cS,singleStk_self,update_singleStk_self]
     have hr : (x::xs).reverse++acc=xs.reverse++(x::acc):=by simp
     rw [hr]
     exact eMo (eST hs (ih oR_ (x::acc) (some x))) (by simp)
   have hencOut : ∀ (inp y oR_ : List Bool) (b : Option Bool),
     EvT stepM
      ⟨some (inl .encOut),(b,qI0),
       cS (MS_.mk inp [] oR_ []).k_
        (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun y))⟩
      (some ⟨some (inl .readTag),(none,qI0),
       cS (MS_.mk inp [] ((delimit y).reverse++oR_) []).k_ nSb⟩)
      (y.length+1):=by
    intro inp y
    induction y with
    | nil =>
     intro oR_ b
     have hs : stepM
       ⟨some (inl .encOut),(b,qI0),
        cS (MS_.mk inp [] oR_ []).k_
         (sSk hf.tm.k₁ [])⟩ =
       some ⟨some (inl .readTag),(none,qI0),
        cS (MS_.mk inp [] (false::oR_) []).k_ nSb⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,singleStk_self,
       hN_,tN_,m0_,iN_,cF_,
       osI]
      congr 1
      rw [uCR,update_singleStk_self,singleStk_nil,
       uCI,MS_.update_2]
      rfl
     simpa [delimit] using eSt hs
    | cons x xs ih =>
     intro oR_ b
     have hinv : hf.outputAlphabet (hf.outputAlphabet.invFun x)=x :=
      hf.outputAlphabet.right_inv x
     have hs : stepM
       ⟨some (inl .encOut),(b,qI0),
        cS (MS_.mk inp [] oR_ []).k_
         (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun (x::xs)))⟩ =
       some ⟨some (inl .encOut),(some x,qI0),
        cS (MS_.mk inp [] (x::true::oR_) []).k_
         (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun xs))⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,singleStk_self,
       mC_,hC_,tC_,mS_,hinv,
       iS_,cT_,gD_,osI]
      congr 1
      rw [uCR,update_singleStk_self,
       uCI,MS_.update_2,
       uCI,MS_.update_2]
      rfl
     have hr : (delimit (x::xs)).reverse++oR_ =
       (delimit xs).reverse++(x::true::oR_):=by
      rw [dRC,aA_];rfl
     rw [hr]
     exact eMo (eST hs (ih (x::true::oR_) (some x))) (by simp)
   have hscanSome : ∀ (s acc blk rest oR_ : List Bool) (b : Option Bool),
     scB acc s=some (blk,rest) →
     EvT stepM
      ⟨some (inl .readTag),(b,qI0),
       cS (MS_.mk s acc oR_ []).k_ nSb⟩
      (some ⟨some (inl .revToF),(some false,qI0),
       cS (MS_.mk rest blk.reverse oR_ []).k_ nSb⟩)
      (blk.length - acc.length+1):=by
    intro s
    induction hn : s.length using Nat.strongRecOn generalizing s with
    | ind n ih =>
     intro acc blk rest oR_ b h
     cases s with
     | nil=>simp [scB] at h
     | cons a t =>
      cases a with
      | false =>
       simp only [scB,osI,Prod.mk.injEq] at h
       rcases h with ⟨rfl,rfl⟩
       have hs : stepM
         ⟨some (inl .readTag),(b,qI0),
          cS (MS_.mk (false::t) acc oR_ []).k_ nSb⟩ =
         some ⟨some (inl .revToF),(some false,qI0),
          cS (MS_.mk t acc oR_ []).k_ nSb⟩ := by
        simp only [stepM,TM2.step,prog,stepAux,cS,MS_.k_,
         hC_,tC_,osI]
        have hf1 : (some false == some true)=false:=rfl
        have hf2 : (some false == some false)=true:=rfl
        rw [hf1,hf2]
        simp only [cF_,cT_]
        congr 1;rw [uCI,MS_.update_0]
       simpa using eSt hs
      | true =>
       cases t with
       | nil=>simp [scB] at h
       | cons x rest' =>
        simp only [scB] at h
        have ⟨_,hle⟩ := scBL h
        simp only [lC_] at hle
        have hs : stepM
          ⟨some (inl .readTag),(b,qI0),
           cS (MS_.mk (true::x::rest') acc oR_ []).k_ nSb⟩ =
          some ⟨some (inl .readTag),(some x,qI0),
           cS (MS_.mk rest' (x::acc) oR_ []).k_ nSb⟩ := by
         simp only [stepM,TM2.step,prog,stepAux,cS,MS_.k_,
          hC_,tC_,bT_,cT_,osI]
         rw [uCI,MS_.update_0]
         simp only [cS,MS_.k_,hC_,tC_,
          iS_,cT_,gD_]
         congr 1
         rw [uCI,MS_.update_0,uCI,
          MS_.update_1]
         rfl
        have hrest:=ih rest'.length (by simp [← hn]) rest' rfl (x::acc) blk rest oR_ (some x) h
        exact eMo (eST hs hrest) (by simp only [lC_];omega)
   have hscanNone : ∀ (s acc oR_ : List Bool) (b : Option Bool),
     scB acc s=none →
     EvT stepM
      ⟨some (inl .readTag),(b,qI0),
       cS (MS_.mk s acc oR_ []).k_ nSb⟩
      (some ⟨some (inl .revOut),(none,qI0),
       cS (MS_.mk [] [] oR_ []).k_ nSb⟩)
      (s.length+acc.length+2):=by
    intro s
    induction hn : s.length using Nat.strongRecOn generalizing s with
    | ind n ih =>
     intro acc oR_ b h
     subst hn
     cases s with
     | nil =>
      have hs : stepM
        ⟨some (inl .readTag),(b,qI0),
         cS (MS_.mk [] acc oR_ []).k_ nSb⟩ =
        some ⟨some (inl .drainCur),(none,qI0),
         cS (MS_.mk [] acc oR_ []).k_ nSb⟩ := by
       simp only [stepM,TM2.step,prog,stepAux,cS,MS_.k_,
        hN_,tN_,osI]
       have h1 : ((none : Option Bool) == some true)=false:=rfl
       have h2 : ((none : Option Bool) == some false)=false:=rfl
       rw [h1,h2]
       simp only [cF_]
       congr 1;rw [uCI,MS_.update_0]
      exact eMo (eST hs (hdrain [] acc oR_ [] none)) (by simp)
     | cons a t =>
      cases a with
      | false=>simp [scB] at h
      | true =>
       cases t with
       | nil =>
        have hs : stepM
          ⟨some (inl .readTag),(b,qI0),
           cS (MS_.mk [true] acc oR_ []).k_ nSb⟩ =
          some ⟨some (inl .drainCur),(none,qI0),
           cS (MS_.mk [] acc oR_ []).k_ nSb⟩ := by
         simp only [stepM,TM2.step,prog,stepAux,cS,MS_.k_,
          hC_,tC_,bT_,cT_,osI]
         rw [uCI,MS_.update_0]
         simp only [cS,MS_.k_,hN_,tN_,
          iN_,cF_]
         rw [uCI,MS_.update_0]
        exact eMo (eST hs (hdrain [] acc oR_ [] none)) (by simp)
       | cons x rest' =>
        simp only [scB] at h
        have hs : stepM
          ⟨some (inl .readTag),(b,qI0),
           cS (MS_.mk (true::x::rest') acc oR_ []).k_ nSb⟩ =
          some ⟨some (inl .readTag),(some x,qI0),
           cS (MS_.mk rest' (x::acc) oR_ []).k_ nSb⟩ := by
         simp only [stepM,TM2.step,prog,stepAux,cS,MS_.k_,
          hC_,tC_,bT_,cT_,osI]
         rw [uCI,MS_.update_0]
         simp only [cS,MS_.k_,hC_,tC_,
          iS_,cT_,gD_]
         congr 1
         rw [uCI,MS_.update_0,uCI,
          MS_.update_1]
         rfl
        have hrest:=ih rest'.length (by simp) rest' rfl (x::acc) oR_ (some x) h
        exact eMo (eST hs hrest) (by simp only [lC_];omega)
   let Cper:=hf.time.eval s0.length+(oBP hf).eval s0.length+3
   have hloop : ∀ (s oR_ : List Bool) (b : Option Bool),s.length ≤ s0.length →
     EvT stepM
      ⟨some (inl .readTag),(b,qI0),
       cS (MS_.mk s [] oR_ []).k_ nSb⟩
      (some ⟨some (inl .revOut),(none,qI0),
       cS (MS_.mk [] [] ((mapBlocksAux f s.length s).reverse++oR_) []).k_ nSb⟩)
      (s.length * Cper+2):=by
    intro s
    induction hn : s.length using Nat.strongRecOn generalizing s with
    | ind n ih =>
     intro oR_ b hle
     subst hn
     cases hsc : scB [] s with
     | none =>
      have hres : mapBlocksAux f s.length s=[]:=by
       cases hlen : s.length with
       | zero=>rfl
       | succ m=>simp [mapBlocksAux,hsc]
      rw [hres,rN_,nA_]
      have h1:=hscanNone s [] oR_ b hsc
      simp only [lN_,add_zero] at h1
      have hmul : s.length ≤ s.length * Cper :=
       Nat.le_mul_of_pos_right _ (by dsimp [Cper];omega)
      exact eMo h1 (by omega)
     | some p =>
      rcases p with ⟨blk,rest⟩
      have ⟨hlen,_⟩ := scBL hsc
      simp only [lN_,nZ_] at hlen
      have h1:=hscanSome s [] blk rest oR_ b hsc
      simp only [lN_,nZ_] at h1
      have h2:=hrevF rest blk.reverse oR_ [] (some false)
      simp only [rR_,aN_,lR_,
       mN_,singleStk_nil] at h2
      have h3_sub : EvT (TM2.step hf.tm.m)
        ⟨some hf.tm.main,qI0,
         sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun blk)⟩
        (some ⟨none,qI0,
         sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun (f blk))⟩)
        (hf.time.eval blk.length):=by
       have ho:=hf.outputsFun blk
       let st:=ho.steps
       have h : (flip bind hf.tm.step)^[st]
         (some (initList hf.tm (List.map hf.inputAlphabet.invFun blk))) =
         Option.map (haltList hf.tm) (some (List.map hf.outputAlphabet.invFun (f blk))) :=
        ho.evals_in_steps
       rw [iLS,mS_,hLS] at h
       exact ⟨⟨st,h⟩,ho.steps_le_m⟩
      have h3:=eLS prog hf.tm.m inr (inl .encOut)
       (fun _=>rfl) none (MS_.mk rest [] oR_ []).k_ h3_sub
      have h4:=hencOut rest (f blk) oR_ none
      have h5:=ih rest.length (by omega) rest rfl ((delimit (f blk)).reverse++oR_) none
       (by omega)
      have hmb : mapBlocksAux f s.length s =
        delimit (f blk)++mapBlocksAux f rest.length rest:=by
       obtain ⟨m,hm⟩ : ∃ m,s.length=m+1:=⟨2 * blk.length+rest.length,by omega⟩
       rw [hm,mapBlocksAux,hsc]
       dsimp only
       congr 1
       exact mapBlocksAux_eq_of_ge f rest m rest.length (by omega) le_rfl
      rw [hmb,rA_,aA_]
      have hblk_le : blk.length ≤ s0.length:=by omega
      have ht_le : hf.time.eval blk.length ≤ hf.time.eval s0.length :=
       poly_eval_mono hf.time hblk_le
      have hout_le : (f blk).length ≤ (oBP hf).eval s0.length :=
       (tOL hf blk).trans (poly_eval_mono (oBP hf) hblk_le)
      have hblk_cost :
        (blk.length+1)+(blk.length+1)+hf.time.eval blk.length+((f blk).length+1) ≤
        (2 * blk.length+1) * Cper:=by
       have hpos : 1 ≤ 2 * blk.length+1:=by omega
       have h2x : (2 * blk.length+1)+(hf.time.eval s0.length+(oBP hf).eval s0.length+2) ≤
         (2 * blk.length+1) * Cper:=by
        have hC : Cper=1+(hf.time.eval s0.length+(oBP hf).eval s0.length+2):=by
         dsimp [Cper];omega
        rw [hC,Nat.mul_add,Nat.mul_one]
        have:=Nat.le_mul_of_pos_left (hf.time.eval s0.length+(oBP hf).eval s0.length+2) hpos
        omega
       omega
      have hdist : s.length * Cper=(2 * blk.length+1) * Cper+rest.length * Cper:=by
       rw [hlen,Nat.add_mul]
      exact eCh (eAp (eAp (eAp h1 h2) h3) h4) h5 (by omega)
   have houtLen : ∀ (s : List Bool),s.length ≤ s0.length →
     (mapBlocksAux f s.length s).length ≤ s.length * (2 * (oBP hf).eval s0.length+1):=by
    intro s
    induction hn : s.length using Nat.strongRecOn generalizing s with
    | ind n ih =>
     intro hle
     subst hn
     cases hsc : scB [] s with
     | none =>
      have hres : mapBlocksAux f s.length s=[]:=by
       cases hlen : s.length with
       | zero=>rfl
       | succ m=>simp [mapBlocksAux,hsc]
      rw [hres];simp
     | some p =>
      rcases p with ⟨blk,rest⟩
      have ⟨hlen,_⟩ := scBL hsc
      simp only [lN_,nZ_] at hlen
      obtain ⟨m,hm⟩ : ∃ m,s.length=m+1:=⟨2 * blk.length+rest.length,by omega⟩
      have hmb : mapBlocksAux f s.length s =
        delimit (f blk)++mapBlocksAux f rest.length rest:=by
       rw [hm,mapBlocksAux,hsc]
       dsimp only
       congr 1
       exact mapBlocksAux_eq_of_ge f rest m rest.length (by omega) le_rfl
      rw [hmb,lA_,lDl]
      have hrest_le:=ih rest.length (by omega) rest rfl (by omega)
      have hf_le : (f blk).length ≤ (oBP hf).eval s0.length :=
       (tOL hf blk).trans (poly_eval_mono (oBP hf) (by dsimp [id];omega))
      have hmul1 : 2 * (f blk).length+1 ≤ (2 * blk.length+1) * (2 * (oBP hf).eval s0.length+1):=by
       have:=Nat.le_mul_of_pos_left (2 * (oBP hf).eval s0.length+1)
        (show 0 < 2 * blk.length+1 by omega)
       omega
      rw [hlen,Nat.add_mul]
      omega
   have hmain:=hloop s0 [] none le_rfl
   simp only [aN_] at hmain
   have hrev:=hrevOut (mapBlocks f s0).reverse [] none
   simp only [rR_,aN_,lR_] at hrev
   have hl:=houtLen s0 le_rfl
   have hT : Tpoly.eval s0.length =
     s0.length * (hf.time.eval s0.length+3 * (oBP hf).eval s0.length+4)+3:=by
    simp [Tpoly]
   have hbound : (s0.length * Cper+2)+((mapBlocks f s0).length+1) ≤ Tpoly.eval s0.length:=by
    rw [hT]
    have hsum : s0.length * Cper+s0.length * (2 * (oBP hf).eval s0.length+1) =
      s0.length * (hf.time.eval s0.length+3 * (oBP hf).eval s0.length+4):=by
     dsimp [Cper];ring
    have hlen' : (mapBlocks f s0).length ≤ s0.length * (2 * (oBP hf).eval s0.length+1):=hl
    omega
   have hall:=eCh (m:=Tpoly.eval s0.length) hmain hrev hbound
   refine ⟨⟨hall.steps,?_⟩,hall.steps_le_m⟩
   have hinit : initList {
      K:=Fin 4 ⊕ hf.tm.K
      k₀ := inl 0
      k₁ := inl 3
      Γ := sumΓ (fun _ : Fin 4=>Bool) hf.tm.Γ
      Λ := ML_ ⊕ hf.tm.Λ
      main:=inl .readTag
      σ := Option Bool × hf.tm.σ
      initialState:=(none,qI0)
      m:=prog
     } (List.map (Equiv.refl Bool).invFun s0) =
     ⟨some (inl .readTag),(none,qI0),
      cS (MS_.mk s0 [] [] []).k_ nSb⟩ := by
    unfold initList
    congr 1;funext k
    cases k with
    | inl i=>fin_cases i <;> simp [cS,MS_.k_]
    | inr j=>simp [cS,nSb]
   have hhalt : Option.map (haltList {
      K:=Fin 4 ⊕ hf.tm.K
      k₀ := inl 0
      k₁ := inl 3
      Γ := sumΓ (fun _ : Fin 4=>Bool) hf.tm.Γ
      Λ := ML_ ⊕ hf.tm.Λ
      main:=inl .readTag
      σ := Option Bool × hf.tm.σ
      initialState:=(none,qI0)
      m:=prog
     }) (some (List.map (Equiv.refl Bool).invFun (mapBlocks f s0))) =
     some ⟨none,(none,qI0),
      cS (MS_.mk [] [] [] (mapBlocks f s0)).k_ nSb⟩ := by
    simp only [mS_];congr 1
    unfold haltList
    congr 1;funext k
    cases k with
    | inl i=>fin_cases i <;> simp [cS,MS_.k_]
    | inr j=>simp [cS,nSb]
   exact Eq.trans (congrArg (fun c=>(flip bind stepM)^[hall.steps] (some c)) hinit)
    (Eq.trans hall.evals_in_steps hhalt.symm)
 }⟩
inductive SL_
 | copyIn | revZ | powCheck | mulOuter | mulInner | mulRestK | mulMove
 | cmpLoop | cmpYes | drainAcc | drainN | drainNTmp
 | emitOuter | emitBlock | emitRestK | drainCand | drainZ | revOut
deriving DecidableEq
def splitLabelEquiv : SL_ ≃ Fin 18 where
 toFun
  | .copyIn=>0 | .revZ=>1 | .powCheck=>2 | .mulOuter=>3
  | .mulInner=>4 | .mulRestK=>5 | .mulMove=>6 | .cmpLoop=>7
  | .cmpYes=>8 | .drainAcc=>9 | .drainN=>10 | .drainNTmp=>11
  | .emitOuter=>12 | .emitBlock=>13 | .emitRestK=>14
  | .drainCand=>15 | .drainZ=>16 | .revOut=>17
 invFun x:=match x.val with
  | 0 => .copyIn | 1 => .revZ | 2 => .powCheck | 3 => .mulOuter
  | 4 => .mulInner | 5 => .mulRestK | 6 => .mulMove | 7 => .cmpLoop
  | 8 => .cmpYes | 9 => .drainAcc | 10 => .drainN | 11 => .drainNTmp
  | 12 => .emitOuter | 13 => .emitBlock | 14 => .emitRestK
  | 15 => .drainCand | 16 => .drainZ | _ => .revOut
 left_inv x:=by cases x <;> rfl
 right_inv x:=by fin_cases x <;> rfl
instance : Fintype SL_:=Fintype.ofEquiv (Fin 18) splitLabelEquiv.symm
structure SS_ where
 inp : List Bool
 zRev : List Bool
 zBuf : List Bool
 nS_ : List Bool
 nTmp : List Bool
 cand : List Bool
 kTmp : List Bool
 acc : List Bool
 prod : List Bool
 oR_ : List Bool
 out : List Bool
def SS_.k_ (st : SS_) : Fin 11 → List Bool
 | ⟨0,_⟩ => st.inp
 | ⟨1,_⟩ => st.zRev
 | ⟨2,_⟩ => st.zBuf
 | ⟨3,_⟩ => st.nS_
 | ⟨4,_⟩ => st.nTmp
 | ⟨5,_⟩ => st.cand
 | ⟨6,_⟩ => st.kTmp
 | ⟨7,_⟩ => st.acc
 | ⟨8,_⟩ => st.prod
 | ⟨9,_⟩ => st.oR_
 | ⟨10,_⟩ => st.out
lemma SS_.u0 (st : SS_) (v : List Bool) : update st.k_ 0 v={ st with inp:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma SS_.u1 (st : SS_) (v : List Bool) : update st.k_ 1 v={ st with zRev:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma SS_.u2 (st : SS_) (v : List Bool) : update st.k_ 2 v={ st with zBuf:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma SS_.u3 (st : SS_) (v : List Bool) : update st.k_ 3 v={ st with nS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma SS_.u4 (st : SS_) (v : List Bool) : update st.k_ 4 v={ st with nTmp:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma SS_.u5 (st : SS_) (v : List Bool) : update st.k_ 5 v={ st with cand:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma SS_.u6 (st : SS_) (v : List Bool) : update st.k_ 6 v={ st with kTmp:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma SS_.u7 (st : SS_) (v : List Bool) : update st.k_ 7 v={ st with acc:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma SS_.u8 (st : SS_) (v : List Bool) : update st.k_ 8 v={ st with prod:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma SS_.u9 (st : SS_) (v : List Bool) : update st.k_ 9 v={ st with oR_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma SS_.u10 (st : SS_) (v : List Bool) : update st.k_ 10 v={ st with out:=v }.k_:=by funext k;fin_cases k <;> rfl
abbrev SplitVar (c : ℕ):=Bool × Fin (c+3) × Option Bool
def spP_ (c : ℕ) : SL_ → TM2.Stmt (fun _ : Fin 11=>Bool) SL_ (SplitVar c)
 | .copyIn =>
  pop 0 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome)
    (push 1 (fun s=>s.2.2.getD false)<|push 3 (fun _=>true)<|goto (fun _ => .copyIn))
    (goto (fun _ => .revZ))
 | .revZ =>
  pop 1 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome)
    (push 2 (fun s=>s.2.2.getD false)<|goto (fun _ => .revZ))
    (push 5 (fun _=>true)<|push 7 (fun _=>true) <|
     load (fun _=>(false,⟨0,by omega⟩,none))<|goto (fun _ => .powCheck))
 | .powCheck =>
  branch (fun s=>decide (s.2.1.val < if s.1 then c+1 else c+2))
   (goto (fun _ => .mulOuter))
   (branch (fun s=>s.1)
    (goto (fun _ => .emitOuter))
    (goto (fun _ => .cmpLoop)))
 | .mulOuter =>
  pop 7 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome)
    (goto (fun _ => .mulInner))
    (goto (fun _ => .mulMove))
 | .mulInner =>
  pop 5 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome)
    (push 6 (fun _=>true)<|push 8 (fun _=>true)<|goto (fun _ => .mulInner))
    (goto (fun _ => .mulRestK))
 | .mulRestK =>
  pop 6 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome)
    (push 5 (fun _=>true)<|goto (fun _ => .mulRestK))
    (goto (fun _ => .mulOuter))
 | .mulMove =>
  pop 8 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome)
    (push 7 (fun _=>true)<|goto (fun _ => .mulMove))
    (load (fun s=>(s.1,⟨min (s.2.1.val+1) (c+2),by omega⟩,none))<|goto (fun _ => .powCheck))
 | .cmpLoop =>
  pop 7 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome)
    (pop 3 (fun s o=>(s.1,s.2.1,o)) <|
     branch (fun s=>s.2.2.isSome)
      (push 4 (fun _=>true)<|goto (fun _ => .cmpLoop))
      (goto (fun _ => .drainAcc)))
    (goto (fun _ => .cmpYes))
 | .cmpYes =>
  pop 4 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome)
    (push 3 (fun _=>true)<|goto (fun _ => .cmpYes))
    (push 5 (fun _=>true)<|push 7 (fun _=>true) <|
     load (fun _=>(false,⟨0,by omega⟩,none))<|goto (fun _ => .powCheck))
 | .drainAcc =>
  pop 7 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .drainAcc)) (goto (fun _ => .drainN))
 | .drainN =>
  pop 3 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .drainN)) (goto (fun _ => .drainNTmp))
 | .drainNTmp =>
  pop 4 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome)
    (goto (fun _ => .drainNTmp))
    (pop 5 (fun s _=>s)<|push 7 (fun _=>true) <|
     load (fun _=>(true,⟨0,by omega⟩,none))<|goto (fun _ => .powCheck))
 | .emitOuter =>
  pop 7 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .emitBlock)) (goto (fun _ => .drainCand))
 | .emitBlock =>
  pop 5 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome)
    (push 6 (fun _=>true) <|
     pop 2 (fun s o=>(s.1,s.2.1,o)) <|
      branch (fun s=>s.2.2.isSome)
       (push 9 (fun _=>true)<|push 9 (fun s=>s.2.2.getD false) <|
        goto (fun _ => .emitBlock))
       (push 9 (fun _=>false)<|goto (fun _ => .emitRestK)))
    (push 9 (fun _=>false)<|goto (fun _ => .emitRestK))
 | .emitRestK =>
  pop 6 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome)
    (push 5 (fun _=>true)<|goto (fun _ => .emitRestK))
    (goto (fun _ => .emitOuter))
 | .drainCand =>
  pop 5 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .drainCand)) (goto (fun _ => .drainZ))
 | .drainZ =>
  pop 2 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .drainZ)) (goto (fun _ => .revOut))
 | .revOut =>
  pop 9 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>s.2.2.isSome)
    (push 10 (fun s=>s.2.2.getD false)<|goto (fun _ => .revOut))
    (load (fun _=>(false,⟨0,by omega⟩,none)) halt)
lemma rep_add_true (a b : ℕ) :
  rp a++rp b=rp (a+b):=by
 simp [rp]
lemma splitForG_polyTime (c : ℕ) :
   Nonempty (TM2ComputableInPolyTime id id (splitForG c)):=by
 let stepS:=TM2.step (spP_ c)
 let e0 : Fin (c+3):=⟨0,by omega⟩
 have hcopyIn : ∀ (inp zRev : List Bool) (nLen : ℕ) (v : SplitVar c),
     EvT stepS
       ⟨some .copyIn,v,(SS_.mk inp zRev [] (rp nLen) [] [] [] [] [] [] []).k_⟩
       (some ⟨some .revZ,(v.1,v.2.1,none),
         (SS_.mk [] (inp.reverse++zRev) [] (rp (inp.length+nLen)) [] [] [] [] [] [] []).k_⟩)
       (inp.length+1):=by
   intro inp
   induction inp with
   | nil =>
     intro zRev nLen v
     have hs : stepS ⟨some .copyIn,v,(SS_.mk [] zRev [] (rp nLen) [] [] [] [] [] [] []).k_⟩ =
         some ⟨some .revZ,(v.1,v.2.1,none),
           (SS_.mk [] zRev [] (rp nLen) [] [] [] [] [] [] []).k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hN_,
         tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u0]
     simpa using eSt hs
   | cons x xs ih =>
     intro zRev nLen v
     have hs : stepS ⟨some .copyIn,v,(SS_.mk (x::xs) zRev [] (rp nLen) [] [] [] [] [] [] []).k_⟩ =
         some ⟨some .copyIn,(v.1,v.2.1,some x),
           (SS_.mk xs (x::zRev) [] (rp (nLen+1)) [] [] [] [] [] [] []).k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hC_,
         tC_,iS_,cT_,gD_,osI]
       congr 1;rw [SS_.u0,SS_.u1,SS_.u3];simp [SS_.k_,rS_]
     have hrest:=ih (x::zRev) (nLen+1) (v.1,v.2.1,some x)
     have hr : (x::xs).reverse++zRev=xs.reverse++(x::zRev):=by simp
     have hl : (x::xs).length+nLen=xs.length+(nLen+1):=by simp;omega
     rw [hr,hl]
     exact eMo (eST hs hrest) (by simp)
 have hrevZ : ∀ (zRev zBuf : List Bool) (nLen : ℕ) (v : SplitVar c),
     EvT stepS
       ⟨some .revZ,v,(SS_.mk [] zRev zBuf (rp nLen) [] [] [] [] [] [] []).k_⟩
       (some ⟨some .powCheck,(false,e0,none),
         (SS_.mk [] [] (zRev.reverse++zBuf) (rp nLen) [] [true] [] [true] [] [] []).k_⟩)
       (zRev.length+1):=by
   intro zRev
   induction zRev with
   | nil =>
     intro zBuf nLen v
     have hs : stepS ⟨some .revZ,v,(SS_.mk [] [] zBuf (rp nLen) [] [] [] [] [] [] []).k_⟩ =
         some ⟨some .powCheck,(false,e0,none),
           (SS_.mk [] [] zBuf (rp nLen) [] [true] [] [true] [] [] []).k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hN_,
         tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u1,SS_.u5,SS_.u7];rfl
     simpa using eSt hs
   | cons x xs ih =>
     intro zBuf nLen v
     have hs : stepS ⟨some .revZ,v,(SS_.mk [] (x::xs) zBuf (rp nLen) [] [] [] [] [] [] []).k_⟩ =
         some ⟨some .revZ,(v.1,v.2.1,some x),
           (SS_.mk [] xs (x::zBuf) (rp nLen) [] [] [] [] [] [] []).k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hC_,
         tC_,iS_,cT_,gD_,osI]
       congr 1;rw [SS_.u1,SS_.u2];rfl
     have hrest:=ih (x::zBuf) nLen (v.1,v.2.1,some x)
     have hr : (x::xs).reverse++zBuf=xs.reverse++(x::zBuf):=by simp
     rw [hr]
     exact eMo (eST hs hrest) (by simp)
 have hmulInner : ∀ (st : SS_) (B K P : ℕ) (v : SplitVar c),
     st.cand=rp B → st.kTmp=rp K → st.prod=rp P →
     EvT stepS ⟨some .mulInner,v,st.k_⟩
       (some ⟨some .mulRestK,(v.1,v.2.1,none),
         { st with cand:=[],kTmp:=rp (B+K),prod:=rp (B+P) }.k_⟩)
       (B+1):=by
   intro st B
   induction B generalizing st with
   | zero =>
     intro K P v hc hk hp
     have hs : stepS ⟨some .mulInner,v,st.k_⟩ =
         some ⟨some .mulRestK,(v.1,v.2.1,none),
           { st with cand:=[],kTmp:=rp K,prod:=rp P }.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hc,rZ_,
         hN_,tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u5];congr 1;cases st;simp_all
     simpa using eSt hs
   | succ B ih =>
     intro K P v hc hk hp
     let st' : SS_:={ st with cand:=rp B,kTmp:=rp (K+1),prod:=rp (P+1) }
     have hs : stepS ⟨some .mulInner,v,st.k_⟩ = some ⟨some .mulInner,(v.1,v.2.1,some true),st'.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hc,rS_,
         hC_,tC_,iS_,cT_,osI]
       congr 1;rw [SS_.u5,SS_.u6,SS_.u8]
       congr 1;cases st;simp_all [st',SS_.k_,rS_]
     have hrest:=ih st' (K+1) (P+1) (v.1,v.2.1,some true) rfl rfl rfl
     have hst_eq : { st' with cand:=[],kTmp:=rep (B+(K+1)) true,prod:=rep (B+(P+1)) true } =
         { st with cand:=[],kTmp:=rp (B+1+K),prod:=rp (B+1+P) }:=by
       cases st;simp only [st'];congr 1 <;> congr 1 <;> omega
     rw [hst_eq] at hrest
     exact eMo (eST hs hrest) (by omega)
 have hmulRestK : ∀ (st : SS_) (K B : ℕ) (v : SplitVar c),
     st.kTmp=rp K → st.cand=rp B →
     EvT stepS ⟨some .mulRestK,v,st.k_⟩
       (some ⟨some .mulOuter,(v.1,v.2.1,none),
         { st with cand:=rp (K+B),kTmp:=[] }.k_⟩)
       (K+1):=by
   intro st K
   induction K generalizing st with
   | zero =>
     intro B v hk hc
     have hs : stepS ⟨some .mulRestK,v,st.k_⟩ =
         some ⟨some .mulOuter,(v.1,v.2.1,none),{ st with cand:=rp B,kTmp:=[] }.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hk,rZ_,
         hN_,tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u6];congr 1;cases st;simp_all
     simpa using eSt hs
   | succ K ih =>
     intro B v hk hc
     let st' : SS_:={ st with cand:=rp (B+1),kTmp:=rp K }
     have hs : stepS ⟨some .mulRestK,v,st.k_⟩ = some ⟨some .mulRestK,(v.1,v.2.1,some true),st'.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hk,rS_,
         hC_,tC_,iS_,cT_,osI]
       congr 1;rw [SS_.u6,SS_.u5];congr 1;cases st;simp_all [st',SS_.k_,rS_]
     have hrest:=ih st' (B+1) (v.1,v.2.1,some true) rfl rfl
     have hst_eq : { st' with cand:=rep (K+(B+1)) true,kTmp:=[] } =
         { st with cand:=rp (K+1+B),kTmp:=[] }:=by
       cases st;simp only [st'];congr 1;congr 1;omega
     rw [hst_eq] at hrest
     exact eMo (eST hs hrest) (by omega)
 have hmulOuter : ∀ (st : SS_) (A B P : ℕ) (v : SplitVar c),
     st.acc=rp A → st.cand=rp B →
     st.kTmp=[] → st.prod=rp P →
     EvT stepS ⟨some .mulOuter,v,st.k_⟩
       (some ⟨some .mulMove,(v.1,v.2.1,none),
         { st with acc:=[],prod:=rp (A * B+P) }.k_⟩)
       (A * (2 * B+3)+1):=by
   intro st A
   induction A generalizing st with
   | zero =>
     intro B P v ha hc hk hp
     have hs : stepS ⟨some .mulOuter,v,st.k_⟩ =
         some ⟨some .mulMove,(v.1,v.2.1,none),{ st with acc:=[],prod:=rp P }.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,ha,rZ_,
         hN_,tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u7];congr 1;cases st;simp_all
     simpa using eSt hs
   | succ A ih =>
     intro B P v ha hc hk hp
     let st1 : SS_:={ st with acc:=rp A }
     have hs : stepS ⟨some .mulOuter,v,st.k_⟩ = some ⟨some .mulInner,(v.1,v.2.1,some true),st1.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,ha,rS_,
         hC_,tC_,iS_,cT_,osI]
       congr 1;rw [SS_.u7]
     have h1:=hmulInner st1 B 0 P (v.1,v.2.1,some true) hc hk hp
     simp only [add_zero] at h1
     let st2 : SS_:={ st1 with cand:=[],kTmp:=rp B,prod:=rp (B+P) }
     have h2:=hmulRestK st2 B 0 (v.1,v.2.1,none) rfl rfl
     simp only [add_zero] at h2
     let st3 : SS_:={ st2 with cand:=rp B,kTmp:=[] }
     have h3:=ih st3 B (B+P) (v.1,v.2.1,none) rfl rfl rfl rfl
     have hst_eq : { st3 with acc:=[],prod:=rep (A * B+(B+P)) true } =
         { st with acc:=[],prod:=rep ((A+1) * B+P) true }:=by
       have h1 : A * B+(B+P)=(A+1) * B+P:=by ring
       cases st;simp_all [st3,st2,st1]
     rw [hst_eq] at h3
     exact eCh (eST hs (eAp h1 h2)) h3 (by ring_nf;omega)
 have hmulMove : ∀ (st : SS_) (P A : ℕ) (v : SplitVar c),
     st.prod=rp P → st.acc=rp A →
     EvT stepS ⟨some .mulMove,v,st.k_⟩
       (some ⟨some .powCheck,(v.1,⟨min (v.2.1.val+1) (c+2),by omega⟩,none),
         { st with acc:=rp (P+A),prod:=[] }.k_⟩)
       (P+1):=by
   intro st P
   induction P generalizing st with
   | zero =>
     intro A v hp ha
     have hs : stepS ⟨some .mulMove,v,st.k_⟩ =
         some ⟨some .powCheck,(v.1,⟨min (v.2.1.val+1) (c+2),by omega⟩,none),
           { st with acc:=rp A,prod:=[] }.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hp,rZ_,
         hN_,tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u8];congr 1;cases st;simp_all
     simpa using eSt hs
   | succ P ih =>
     intro A v hp ha
     let st' : SS_:={ st with acc:=rp (A+1),prod:=rp P }
     have hs : stepS ⟨some .mulMove,v,st.k_⟩ = some ⟨some .mulMove,(v.1,v.2.1,some true),st'.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hp,rS_,
         hC_,tC_,iS_,cT_,osI]
       congr 1;rw [SS_.u8,SS_.u7];congr 1;cases st;simp_all [st',SS_.k_,rS_]
     have hrest:=ih st' (A+1) (v.1,v.2.1,some true) rfl rfl
     have hst_eq : { st' with acc:=rep (P+(A+1)) true,prod:=[] } =
         { st with acc:=rp (P+1+A),prod:=[] }:=by
       cases st;simp only [st'];congr 1;congr 1;omega
     rw [hst_eq] at hrest
     exact eMo (eST hs hrest) (by omega)
 have hpowLoop : ∀ (phase : Bool) (rem e B : ℕ) (he : e+rem=if phase then c+1 else c+2)
     (st : SS_) (b : Option Bool),
     st.cand=rp B → st.kTmp=[] →
     st.acc=rp (B ^ e) → st.prod=[] →
     EvT stepS
       ⟨some .powCheck,(phase,⟨e,by split_ifs at he <;> omega⟩,b),st.k_⟩
       (some ⟨some (if phase then .emitOuter else .cmpLoop),
         (phase,⟨if phase then c+1 else c+2,by split_ifs <;> omega⟩,if rem=0 then b else none),
         { st with acc:=rep (B ^ (if phase then c+1 else c+2)) true }.k_⟩)
       (rem * ((B ^ (if phase then c+1 else c+2)+1) * (3 * B+3)+3)+1):=by
   intro phase rem
   induction rem with
   | zero =>
     intro e B he st b hc hk ha hp
     have heeq : e=if phase then c+1 else c+2:=by omega
     subst heeq
     have hs : stepS ⟨some .powCheck,(phase,⟨if phase then c+1 else c+2,by split_ifs <;> omega⟩,b),st.k_⟩ =
         some ⟨some (if phase then .emitOuter else .cmpLoop),
           (phase,⟨if phase then c+1 else c+2,by split_ifs <;> omega⟩,b),
           { st with acc:=rep (B ^ (if phase then c+1 else c+2)) true }.k_⟩ := by
       cases phase
       · simp only [Bool.false_eq_true,↓reduceIte,stepS,TM2.step,spP_,stepAux,
           lt_self_iff_false,decide_false,cF_,osI]
         congr 1;congr 1;cases st;simp_all
       · simp only [↓reduceIte,stepS,TM2.step,spP_,stepAux,
           lt_self_iff_false,decide_false,cF_,cT_,osI]
         congr 1;congr 1;cases st;simp_all
     simpa using eSt hs
   | succ rem ih =>
     intro e B he st b hc hk ha hp
     let target:=if phase then c+1 else c+2
     have hlt : e < target:=by dsimp [target];omega
     have hs : stepS ⟨some .powCheck,(phase,⟨e,by split_ifs at he <;> omega⟩,b),st.k_⟩ =
         some ⟨some .mulOuter,(phase,⟨e,by split_ifs at he <;> omega⟩,b),st.k_⟩ := by
       have hdec : decide (e < if phase then c+1 else c+2)=true:=decide_eq_true hlt
       simp [stepS,TM2.step,spP_,stepAux,hdec]
     have hmul:=hmulOuter st (B ^ e) B 0 (phase,⟨e,by split_ifs at he <;> omega⟩,b) ha hc hk hp
     simp only [add_zero] at hmul
     let st1 : SS_:={ st with acc:=[],prod:=rp (B ^ e * B) }
     have hmov:=hmulMove st1 (B ^ e * B) 0 (phase,⟨e,by split_ifs at he <;> omega⟩,none) rfl rfl
     simp only [add_zero] at hmov
     have hmin : min (e+1) (c+2)=e+1:=by split_ifs at he <;> omega
     have hpow_succ : B ^ e * B=B ^ (e+1):=(pow_succ B e).symm
     let st2 : SS_:={ st1 with acc:=rep (B ^ (e+1)) true,prod:=[] }
     have hst2_eq : { st1 with acc:=rp (B ^ e * B),prod:=[] }=st2:=by
       simp [st2,hpow_succ]
     have hvar_eq : (phase,(⟨min (e+1) (c+2),by omega⟩ : Fin (c+3)),(none : Option Bool)) =
         (phase,⟨e+1,by split_ifs at he <;> omega⟩,none):=by
       simp [hmin]
     rw [hst2_eq,hvar_eq] at hmov
     have hrest:=ih (e+1) B (by omega) st2 none hc hk rfl rfl
     have hst_final : { st2 with acc:=rp (B ^ target) } =
         { st with acc:=rp (B ^ target) }:=by
       cases st;simp_all [st2,st1]
     have hif_zero : (if rem=0 then (none : Option Bool) else none)=none:=by split_ifs <;> rfl
     rw [hst_final,hif_zero] at hrest
     have hBe_le : B ^ e ≤ B ^ target+1:=by
       cases B with
       | zero=>cases e <;> simp
       | succ B' => exact (Nat.pow_le_pow_right (Nat.succ_pos B') (by omega)).trans (Nat.le_succ _)
     have hstep_le : 1+(B ^ e * (2 * B+3)+1)+(B ^ e * B+1) ≤
         (B ^ target+1) * (3 * B+3)+3:=by
       have h1 : B ^ e * (2 * B+3)+B ^ e * B=B ^ e * (3 * B+3):=by ring
       have h2 : B ^ e * (3 * B+3) ≤ (B ^ target+1) * (3 * B+3):=Nat.mul_le_mul_right _ hBe_le
       omega
     exact eCh (eST hs (eAp hmul hmov)) hrest (by
       have : (rem+1) * ((B ^ target+1) * (3 * B+3)+3) =
           rem * ((B ^ target+1) * (3 * B+3)+3)+((B ^ target+1) * (3 * B+3)+3):=by ring
       dsimp only [target] at this hstep_le ⊢
       omega)
 have hcmpLe : ∀ (st : SS_) (A N T : ℕ) (v : SplitVar c),
     A ≤ N → st.acc=rp A → st.nS_=rp N →
     st.nTmp=rp T →
     EvT stepS ⟨some .cmpLoop,v,st.k_⟩
       (some ⟨some .cmpYes,(v.1,v.2.1,none),
         { st with acc:=[],nS_:=rp (N - A),nTmp:=rp (A+T) }.k_⟩)
       (A+1):=by
   intro st A
   induction A generalizing st with
   | zero =>
     intro N T v _ ha hn ht
     have hs : stepS ⟨some .cmpLoop,v,st.k_⟩ =
         some ⟨some .cmpYes,(v.1,v.2.1,none),
           { st with acc:=[],nS_:=rp N,nTmp:=rp T }.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,ha,rZ_,
         hN_,tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u7];congr 1;cases st;simp_all
     simpa using eSt hs
   | succ A ih =>
     intro N T v hle ha hn ht
     cases N with
     | zero=>omega
     | succ N' =>
       let st' : SS_:={ st with acc:=rp A,nS_:=rp N',nTmp:=rp (T+1) }
       have hs : stepS ⟨some .cmpLoop,v,st.k_⟩ = some ⟨some .cmpLoop,(v.1,v.2.1,some true),st'.k_⟩ := by
         simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,ha,rS_,
           hC_,tC_,iS_,cT_,osI]
         rw [SS_.u7]
         simp only [SS_.k_,hn,rS_,hC_,tC_,
           iS_,cT_]
         congr 1;rw [SS_.u3,SS_.u4];congr 1;cases st;simp_all [st',SS_.k_,rS_]
       have hrest:=ih st' N' (T+1) (v.1,v.2.1,some true) (by omega) rfl rfl rfl
       have hst_eq : { st' with acc:=[],nS_:=rp (N' - A),nTmp:=rep (A+(T+1)) true } =
           { st with acc:=[],nS_:=rep (N' + 1 - (A+1)) true,nTmp:=rp (A+1+T) }:=by
         cases st;simp only [st'];congr 1 <;> congr 1 <;> omega
       rw [hst_eq] at hrest
       exact eMo (eST hs hrest) (by omega)
 have hcmpGt : ∀ (st : SS_) (N A T : ℕ) (v : SplitVar c),
     N < A → st.acc=rp A → st.nS_=rp N →
     st.nTmp=rp T →
     EvT stepS ⟨some .cmpLoop,v,st.k_⟩
       (some ⟨some .drainAcc,(v.1,v.2.1,none),
         { st with acc:=rp (A - N - 1),nS_:=[],nTmp:=rp (N+T) }.k_⟩)
       (N+1):=by
   intro st N
   induction N generalizing st with
   | zero =>
     intro A T v hlt ha hn ht
     cases A with
     | zero=>omega
     | succ A' =>
       have hs : stepS ⟨some .cmpLoop,v,st.k_⟩ =
           some ⟨some .drainAcc,(v.1,v.2.1,none),
             { st with acc:=rp A',nS_:=[],nTmp:=rp T }.k_⟩ := by
         simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,ha,rS_,
           hC_,tC_,iS_,cT_,osI]
         rw [SS_.u7]
         simp only [SS_.k_,hn,rZ_,hN_,tN_,
           iN_,cF_]
         congr 1;rw [SS_.u3];congr 1;cases st;simp_all
       simpa using eSt hs
   | succ N ih =>
     intro A T v hlt ha hn ht
     cases A with
     | zero=>omega
     | succ A' =>
       let st' : SS_:={ st with acc:=rp A',nS_:=rp N,nTmp:=rp (T+1) }
       have hs : stepS ⟨some .cmpLoop,v,st.k_⟩ = some ⟨some .cmpLoop,(v.1,v.2.1,some true),st'.k_⟩ := by
         simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,ha,rS_,
           hC_,tC_,iS_,cT_,osI]
         rw [SS_.u7]
         simp only [SS_.k_,hn,rS_,hC_,tC_,
           iS_,cT_]
         congr 1;rw [SS_.u3,SS_.u4];congr 1;cases st;simp_all [st',SS_.k_,rS_]
       have hrest:=ih st' A' (T+1) (v.1,v.2.1,some true) (by omega) rfl rfl rfl
       have hst_eq : { st' with acc:=rp (A' - N - 1),nS_:=[],nTmp:=rep (N+(T+1)) true } =
           { st with acc:=rep (A' + 1 - (N+1) - 1) true,nS_:=[],nTmp:=rp (N+1+T) }:=by
         cases st;simp only [st'];congr 1 <;> congr 1 <;> omega
       rw [hst_eq] at hrest
       exact eMo (eST hs hrest) (by omega)
 have hcmpYes : ∀ (st : SS_) (T M K : ℕ) (v : SplitVar c),
     st.nTmp=rp T → st.nS_=rp M →
     st.cand=rp K → st.acc=[] →
     EvT stepS ⟨some .cmpYes,v,st.k_⟩
       (some ⟨some .powCheck,(false,e0,none),
         { st with nS_:=rp (T+M),nTmp:=[],cand:=rp (K+1),acc:=[true] }.k_⟩)
       (T+1):=by
   intro st T
   induction T generalizing st with
   | zero =>
     intro M K v ht hn hc ha
     have hs : stepS ⟨some .cmpYes,v,st.k_⟩ =
         some ⟨some .powCheck,(false,e0,none),
           { st with nS_:=rp M,nTmp:=[],cand:=rp (K+1),acc:=[true] }.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,ht,rZ_,
         hN_,tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u4,SS_.u5,SS_.u7];congr 1;cases st;simp_all [SS_.k_,rS_]
     simpa using eSt hs
   | succ T ih =>
     intro M K v ht hn hc ha
     let st' : SS_:={ st with nS_:=rp (M+1),nTmp:=rp T }
     have hs : stepS ⟨some .cmpYes,v,st.k_⟩ = some ⟨some .cmpYes,(v.1,v.2.1,some true),st'.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,ht,rS_,
         hC_,tC_,iS_,cT_,osI]
       congr 1;rw [SS_.u4,SS_.u3];congr 1;cases st;simp_all [st',SS_.k_,rS_]
     have hrest:=ih st' (M+1) K (v.1,v.2.1,some true) rfl rfl hc ha
     have hst_eq : { st' with nS_:=rep (T+(M+1)) true,nTmp:=[],cand:=rp (K+1),acc:=[true] } =
         { st with nS_:=rp (T+1+M),nTmp:=[],cand:=rp (K+1),acc:=[true] }:=by
       cases st;simp only [st'];congr 1;congr 1;omega
     rw [hst_eq] at hrest
     exact eMo (eST hs hrest) (by omega)
 have hdrainAcc : ∀ (st : SS_) (v : SplitVar c),
     EvT stepS ⟨some .drainAcc,v,st.k_⟩
       (some ⟨some .drainN,(v.1,v.2.1,none),{ st with acc:=[] }.k_⟩)
       (st.acc.length+1):=by
   intro st
   induction hlen : st.acc generalizing st with
   | nil =>
     intro v
     have hs : stepS ⟨some .drainAcc,v,st.k_⟩ =
         some ⟨some .drainN,(v.1,v.2.1,none),{ st with acc:=[] }.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hlen,
         hN_,tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u7]
     simpa [hlen] using eSt hs
   | cons x xs ih =>
     intro v
     let st' : SS_:={ st with acc:=xs }
     have hs : stepS ⟨some .drainAcc,v,st.k_⟩ = some ⟨some .drainAcc,(v.1,v.2.1,some x),st'.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hlen,
         hC_,tC_,iS_,cT_,osI]
       congr 1;rw [SS_.u7]
     have hrest:=ih st' rfl (v.1,v.2.1,some x)
     have heq : { st' with acc:=[] }={ st with acc:=[] }:=by cases st;rfl
     rw [heq] at hrest
     exact eMo (eST hs hrest) (by simp)
 have hdrainN : ∀ (st : SS_) (v : SplitVar c),
     EvT stepS ⟨some .drainN,v,st.k_⟩
       (some ⟨some .drainNTmp,(v.1,v.2.1,none),{ st with nS_:=[] }.k_⟩)
       (st.nS_.length+1):=by
   intro st
   induction hlen : st.nS_ generalizing st with
   | nil =>
     intro v
     have hs : stepS ⟨some .drainN,v,st.k_⟩ =
         some ⟨some .drainNTmp,(v.1,v.2.1,none),{ st with nS_:=[] }.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hlen,
         hN_,tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u3]
     simpa [hlen] using eSt hs
   | cons x xs ih =>
     intro v
     let st' : SS_:={ st with nS_:=xs }
     have hs : stepS ⟨some .drainN,v,st.k_⟩ = some ⟨some .drainN,(v.1,v.2.1,some x),st'.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hlen,
         hC_,tC_,iS_,cT_,osI]
       congr 1;rw [SS_.u3]
     have hrest:=ih st' rfl (v.1,v.2.1,some x)
     have heq : { st' with nS_:=[] }={ st with nS_:=[] }:=by cases st;rfl
     rw [heq] at hrest
     exact eMo (eST hs hrest) (by simp)
 have hdrainNTmp : ∀ (st : SS_) (K : ℕ) (v : SplitVar c),
     st.cand=rp (K+1) → st.acc=[] →
     EvT stepS ⟨some .drainNTmp,v,st.k_⟩
       (some ⟨some .powCheck,(true,e0,none),
         { st with nTmp:=[],cand:=rp K,acc:=[true] }.k_⟩)
       (st.nTmp.length+1):=by
   intro st
   induction hlen : st.nTmp generalizing st with
   | nil =>
     intro K v hc ha
     have hs : stepS ⟨some .drainNTmp,v,st.k_⟩ =
         some ⟨some .powCheck,(true,e0,none),
           { st with nTmp:=[],cand:=rp K,acc:=[true] }.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hlen,
         hN_,tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u4,SS_.u5,SS_.u7]
       congr 1;cases st;simp_all [SS_.k_,rS_]
     simpa [hlen] using eSt hs
   | cons x xs ih =>
     intro K v hc ha
     let st' : SS_:={ st with nTmp:=xs }
     have hs : stepS ⟨some .drainNTmp,v,st.k_⟩ = some ⟨some .drainNTmp,(v.1,v.2.1,some x),st'.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hlen,
         hC_,tC_,iS_,cT_,osI]
       congr 1;rw [SS_.u4]
     have hrest:=ih st' rfl K (v.1,v.2.1,some x) hc ha
     have heq : { st' with nTmp:=[],cand:=rp K,acc:=[true] } =
         { st with nTmp:=[],cand:=rp K,acc:=[true] }:=by cases st;rfl
     rw [heq] at hrest
     exact eMo (eST hs hrest) (by simp)
 have hsearch : ∀ (rem k : ℕ) (z : List Bool),
     k+rem=ell c z.length →
     EvT stepS
       ⟨some .powCheck,(false,e0,none),
         (SS_.mk [] [] z (rp z.length) [] (rp (k+1)) [] [true] [] [] []).k_⟩
       (some ⟨some .powCheck,(true,e0,none),
         (SS_.mk [] [] z [] [] (rp (ell c z.length)) [] [true] [] [] []).k_⟩)
       ((rem+1) * ((c+2) * ((2 ^ (c+2) * z.length+2) * (3 * z.length+6)+3)+2 * z.length+4) +
         2 ^ (c+2) * z.length+2 * z.length+5):=by
   intro rem
   induction rem with
   | zero =>
     intro k z hk
     have hkeq : k=ell c z.length:=by omega
     subst hkeq
     let B:=ell c z.length+1
     let st0 : SS_:=SS_.mk [] [] z (rp z.length) [] (rp B) [] [true] [] [] []
     have hp:=hpowLoop false (c+2) 0 B (by simp) st0 none rfl rfl rfl rfl
     simp only [Bool.false_eq_true,↓reduceIte,Nat.add_eq_zero_iff,OfNat.ofNat_ne_zero,and_false] at hp
     let st1 : SS_:={ st0 with acc:=rep (B ^ (c+2)) true }
     have hgt : z.length < B ^ (c+2):=(ell_spec c z.length).2
     have hcmp:=hcmpGt st1 z.length (B ^ (c+2)) 0 (false,⟨c+2,by omega⟩,none) hgt rfl rfl rfl
     simp only [add_zero] at hcmp
     let st2 : SS_:={ st1 with acc:=rep (B ^ (c+2) - z.length - 1) true,nS_:=[],nTmp:=rp z.length }
     have hd1:=hdrainAcc st2 (false,⟨c+2,by omega⟩,none)
     let st3 : SS_:={ st2 with acc:=[] }
     have hd2:=hdrainN st3 (false,⟨c+2,by omega⟩,none)
     let st4 : SS_:={ st3 with nS_:=[] }
     have hd3:=hdrainNTmp st4 (ell c z.length) (false,⟨c+2,by omega⟩,none) rfl rfl
     have hst_end : { st4 with nTmp:=[],cand:=rp (ell c z.length),acc:=[true] } =
         SS_.mk [] [] z [] [] (rp (ell c z.length)) [] [true] [] [] []:=rfl
     rw [hst_end] at hd3
     have hB_le : B ≤ z.length+1:=by have:=ell_le c z.length;dsimp [B];omega
     have hBpow_le : B ^ (c+2) ≤ 2 ^ (c+2) * z.length+1:=ell_succ_pow_le c z.length
     have hmul_le : (B ^ (c+2)+1) * (3 * B+3) ≤ (2 ^ (c+2) * z.length+2) * (3 * z.length+6) :=
       Nat.mul_le_mul (by omega) (by omega)
     have hpow_le : (c+2) * ((B ^ (c+2)+1) * (3 * B+3)+3)+1 ≤
         (c+2) * ((2 ^ (c+2) * z.length+2) * (3 * z.length+6)+3)+1 :=
       Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmul_le _)) 1
     have hlen2 : st2.acc.length=B ^ (c+2) - z.length - 1:=by simp [st2]
     have hlen3 : st3.nS_.length=0:=rfl
     have hlen4 : st4.nTmp.length=z.length:=by simp [st4,st3,st2]
     exact eCh (eAp (eAp (eAp hp hcmp) hd1) hd2) hd3 (by omega)
   | succ rem ih =>
     intro k z hk
     let B:=k+1
     let st0 : SS_:=SS_.mk [] [] z (rp z.length) [] (rp B) [] [true] [] [] []
     have hp:=hpowLoop false (c+2) 0 B (by simp) st0 none rfl rfl rfl rfl
     simp only [Bool.false_eq_true,↓reduceIte,Nat.add_eq_zero_iff,OfNat.ofNat_ne_zero,and_false] at hp
     let st1 : SS_:={ st0 with acc:=rep (B ^ (c+2)) true }
     have hle : B ^ (c+2) ≤ z.length:=by
       have h1 : B ≤ ell c z.length:=by dsimp [B];omega
       exact (Nat.pow_le_pow_left h1 (c+2)).trans (ell_spec c z.length).1
     have hcmp:=hcmpLe st1 (B ^ (c+2)) z.length 0 (false,⟨c+2,by omega⟩,none) hle rfl rfl rfl
     simp only [add_zero] at hcmp
     let st2 : SS_:={ st1 with acc:=[],nS_:=rep (z.length - B ^ (c+2)) true,nTmp:=rep (B ^ (c+2)) true }
     have hyes:=hcmpYes st2 (B ^ (c+2)) (z.length - B ^ (c+2)) B (false,⟨c+2,by omega⟩,none) rfl rfl rfl rfl
     have hadd : B ^ (c+2)+(z.length - B ^ (c+2))=z.length:=by omega
     have hst_next : { st2 with nS_:=rep (B ^ (c+2)+(z.length - B ^ (c+2))) true,nTmp:=[],cand:=rp (B+1),acc:=[true] } =
         SS_.mk [] [] z (rp z.length) [] (rp (k+1+1)) [] [true] [] [] []:=by
       simp [st2,st1,st0,hadd,B]
     rw [hst_next] at hyes
     have hrest:=ih (k+1) z (by omega)
     have hB_le : B ≤ z.length+1:=by have:=ell_le c z.length;dsimp [B];omega
     have hBpow_le : B ^ (c+2) ≤ 2 ^ (c+2) * z.length+1:=by
       have h1 : B ≤ ell c z.length+1:=by dsimp [B];omega
       exact (Nat.pow_le_pow_left h1 (c+2)).trans (ell_succ_pow_le c z.length)
     have hmul_le : (B ^ (c+2)+1) * (3 * B+3) ≤ (2 ^ (c+2) * z.length+2) * (3 * z.length+6) :=
       Nat.mul_le_mul (by omega) (by omega)
     have hpow_le : (c+2) * ((B ^ (c+2)+1) * (3 * B+3)+3)+1 ≤
         (c+2) * ((2 ^ (c+2) * z.length+2) * (3 * z.length+6)+3)+1 :=
       Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmul_le _)) 1
     have hstep_dist : ((rem+1+1) * ((c+2) * ((2 ^ (c+2) * z.length+2) * (3 * z.length+6)+3)+2 * z.length+4)) =
         ((rem+1) * ((c+2) * ((2 ^ (c+2) * z.length+2) * (3 * z.length+6)+3)+2 * z.length+4)) +
         ((c+2) * ((2 ^ (c+2) * z.length+2) * (3 * z.length+6)+3)+2 * z.length+4):=by ring
     exact eCh (eAp (eAp hp hcmp) hyes) hrest (by omega)
 have hemitRestK : ∀ (st : SS_) (K B : ℕ) (v : SplitVar c),
     st.kTmp=rp K → st.cand=rp B →
     EvT stepS ⟨some .emitRestK,v,st.k_⟩
       (some ⟨some .emitOuter,(v.1,v.2.1,none),
         { st with cand:=rp (K+B),kTmp:=[] }.k_⟩)
       (K+1):=by
   intro st K
   induction K generalizing st with
   | zero =>
     intro B v hk hc
     have hs : stepS ⟨some .emitRestK,v,st.k_⟩ =
         some ⟨some .emitOuter,(v.1,v.2.1,none),{ st with cand:=rp B,kTmp:=[] }.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hk,rZ_,
         hN_,tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u6];congr 1;cases st;simp_all
     simpa using eSt hs
   | succ K ih =>
     intro B v hk hc
     let st' : SS_:={ st with cand:=rp (B+1),kTmp:=rp K }
     have hs : stepS ⟨some .emitRestK,v,st.k_⟩ = some ⟨some .emitRestK,(v.1,v.2.1,some true),st'.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hk,rS_,
         hC_,tC_,iS_,cT_,osI]
       congr 1;rw [SS_.u6,SS_.u5];congr 1;cases st;simp_all [st',SS_.k_,rS_]
     have hrest:=ih st' (B+1) (v.1,v.2.1,some true) rfl rfl
     have hst_eq : { st' with cand:=rep (K+(B+1)) true,kTmp:=[] } =
         { st with cand:=rp (K+1+B),kTmp:=[] }:=by
       cases st;simp only [st'];congr 1;congr 1;omega
     rw [hst_eq] at hrest
     exact eMo (eST hs hrest) (by omega)
 have hemitBlock : ∀ (k m : ℕ) (z oR_ : List Bool) (accLen : ℕ) (v : SplitVar c),
     EvT stepS
       ⟨some .emitBlock,v,
         (SS_.mk [] [] z [] [] (rp k) (rp m) (rp accLen) [] oR_ []).k_⟩
       (some ⟨some .emitOuter,(v.1,v.2.1,none),
         (SS_.mk [] [] (z.drop k) [] [] (rp (k+m)) [] (rp accLen) []
           ((delimit (z.take k)).reverse++oR_) []).k_⟩)
       (2 * k+m+2):=by
   intro k
   induction k with
   | zero =>
     intro m z oR_ accLen v
     let st0 : SS_:=SS_.mk [] [] z [] [] [] (rp m) (rp accLen) [] oR_ []
     let st1 : SS_:={ st0 with oR_:=false::oR_ }
     have hs : stepS ⟨some .emitBlock,v,st0.k_⟩ = some ⟨some .emitRestK,(v.1,v.2.1,none),st1.k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,st0,SS_.k_,
         tN_,osI]
       rw [SS_.u5,SS_.u9];rfl
     have hr:=hemitRestK st1 m 0 (v.1,v.2.1,none) rfl rfl
     simp only [add_zero] at hr
     simpa [st0,st1,delimit] using eST hs hr
   | succ k ih =>
     intro m z oR_ accLen v
     cases z with
     | nil =>
       let st0 : SS_:=SS_.mk [] [] [] [] [] (rp (k+1)) (rp m) (rp accLen) [] oR_ []
       let st1 : SS_:={ st0 with cand:=rp k,kTmp:=rp (m+1),oR_:=false::oR_ }
       have hs : stepS ⟨some .emitBlock,v,st0.k_⟩ = some ⟨some .emitRestK,(v.1,v.2.1,none),st1.k_⟩ := by
         simp only [stepS,TM2.step,spP_,stepAux,st0,SS_.k_,rS_,
           hC_,tC_,iS_,cT_,osI]
         rw [SS_.u5,SS_.u6]
         simp only [SS_.k_,hN_,tN_,iN_,cF_]
         congr 1;rw [SS_.u2,SS_.u9];simp [st0,st1,SS_.k_,rS_]
       have hr:=hemitRestK st1 (m+1) k (v.1,v.2.1,none) rfl rfl
       have hadd : m+1+k=k+1+m:=by omega
       have heq : { st1 with cand:=rp (m+1+k),kTmp:=[] } =
           SS_.mk [] [] [] [] [] (rp (k+1+m)) [] (rp accLen) [] (false::oR_) []:=by
         simp [st1,st0,hadd]
       rw [heq] at hr
       exact eMo (eST hs hr) (by omega)
     | cons b zs =>
       let st0 : SS_:=SS_.mk [] [] (b::zs) [] [] (rp (k+1)) (rp m) (rp accLen) [] oR_ []
       let st1 : SS_:=SS_.mk [] [] zs [] [] (rp k) (rp (m+1)) (rp accLen) [] (b::true::oR_) []
       have hs : stepS ⟨some .emitBlock,v,st0.k_⟩ = some ⟨some .emitBlock,(v.1,v.2.1,some b),st1.k_⟩ := by
         simp only [stepS,TM2.step,spP_,stepAux,st0,SS_.k_,rS_,
           hC_,tC_,iS_,cT_,osI]
         rw [SS_.u5,SS_.u6]
         simp only [SS_.k_,hC_,tC_,iS_,cT_,
           gD_]
         congr 1;rw [SS_.u2,SS_.u9,SS_.u9];simp [st1,SS_.k_,rS_]
       have hrest:=ih (m+1) zs (b::true::oR_) accLen (v.1,v.2.1,some b)
       have hadd : k+(m+1)=k+1+m:=by omega
       have hdel : (delimit ((b::zs).take (k+1))).reverse++oR_ =
           (delimit (zs.take k)).reverse++(b::true::oR_):=by
         simp only [List.take_succ_cons,dRC,aA_];rfl
       rw [hadd] at hrest
       simp only [List.drop_succ_cons]
       rw [hdel]
       exact eMo (eST hs hrest) (by omega)
 have hemitOuter : ∀ (t ℓ : ℕ) (z oR_ : List Bool) (v : SplitVar c),
     EvT stepS
       ⟨some .emitOuter,v,
         (SS_.mk [] [] z [] [] (rep ℓ true) [] (rp t) [] oR_ []).k_⟩
       (some ⟨some .drainCand,(v.1,v.2.1,none),
         (SS_.mk [] [] (z.drop (t * ℓ)) [] [] (rep ℓ true) [] [] []
           ((encB (spB t ℓ z)).reverse++oR_) []).k_⟩)
       (t * (2 * ℓ + 3)+1):=by
   intro t
   induction t with
   | zero =>
     intro ℓ z oR_ v
     have hs : stepS ⟨some .emitOuter,v,
         (SS_.mk [] [] z [] [] (rep ℓ true) [] [] [] oR_ []).k_⟩ =
         some ⟨some .drainCand,(v.1,v.2.1,none),
           (SS_.mk [] [] z [] [] (rep ℓ true) [] [] [] oR_ []).k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hN_,
         tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u7]
     simpa [spB,encB] using eSt hs
   | succ t ih =>
     intro ℓ z oR_ v
     have hs : stepS ⟨some .emitOuter,v,
         (SS_.mk [] [] z [] [] (rep ℓ true) [] (rp (t+1)) [] oR_ []).k_⟩ =
         some ⟨some .emitBlock,(v.1,v.2.1,some true),
           (SS_.mk [] [] z [] [] (rep ℓ true) [] (rp t) [] oR_ []).k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,rS_,
         hC_,tC_,iS_,cT_,osI]
       congr 1;rw [SS_.u7]
     have hb:=hemitBlock ℓ 0 z oR_ t (v.1,v.2.1,some true)
     simp only [add_zero] at hb
     have hrest:=ih ℓ (z.drop ℓ) ((delimit (z.take ℓ)).reverse++oR_) (v.1,v.2.1,none)
     have hdrop : (z.drop ℓ).drop (t * ℓ)=z.drop ((t+1) * ℓ):=by
       rw [List.drop_drop];congr 1;ring
     have henc : (encB (spB (t+1) ℓ z)).reverse++oR_ =
         (encB (spB t ℓ (z.drop ℓ))).reverse++((delimit (z.take ℓ)).reverse++oR_):=by
       simp [spB,encB]
     rw [hdrop] at hrest
     rw [henc]
     exact eCh (eST hs hb) hrest (by ring_nf;omega)
 have hdrainCand : ∀ (z cand oR_ : List Bool) (v : SplitVar c),
     EvT stepS
       ⟨some .drainCand,v,(SS_.mk [] [] z [] [] cand [] [] [] oR_ []).k_⟩
       (some ⟨some .drainZ,(v.1,v.2.1,none),(SS_.mk [] [] z [] [] [] [] [] [] oR_ []).k_⟩)
       (cand.length+1):=by
   intro z cand
   induction cand with
   | nil =>
     intro oR_ v
     have hs : stepS ⟨some .drainCand,v,(SS_.mk [] [] z [] [] [] [] [] [] oR_ []).k_⟩ =
         some ⟨some .drainZ,(v.1,v.2.1,none),(SS_.mk [] [] z [] [] [] [] [] [] oR_ []).k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hN_,
         tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u5]
     simpa using eSt hs
   | cons x xs ih =>
     intro oR_ v
     have hs : stepS ⟨some .drainCand,v,(SS_.mk [] [] z [] [] (x::xs) [] [] [] oR_ []).k_⟩ =
         some ⟨some .drainCand,(v.1,v.2.1,some x),(SS_.mk [] [] z [] [] xs [] [] [] oR_ []).k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hC_,
         tC_,iS_,cT_,osI]
       congr 1;rw [SS_.u5]
     exact eMo (eST hs (ih oR_ (v.1,v.2.1,some x))) (by simp)
 have hdrainZ : ∀ (z oR_ : List Bool) (v : SplitVar c),
     EvT stepS
       ⟨some .drainZ,v,(SS_.mk [] [] z [] [] [] [] [] [] oR_ []).k_⟩
       (some ⟨some .revOut,(v.1,v.2.1,none),(SS_.mk [] [] [] [] [] [] [] [] [] oR_ []).k_⟩)
       (z.length+1):=by
   intro z
   induction z with
   | nil =>
     intro oR_ v
     have hs : stepS ⟨some .drainZ,v,(SS_.mk [] [] [] [] [] [] [] [] [] oR_ []).k_⟩ =
         some ⟨some .revOut,(v.1,v.2.1,none),(SS_.mk [] [] [] [] [] [] [] [] [] oR_ []).k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hN_,
         tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u2]
     simpa using eSt hs
   | cons x xs ih =>
     intro oR_ v
     have hs : stepS ⟨some .drainZ,v,(SS_.mk [] [] (x::xs) [] [] [] [] [] [] oR_ []).k_⟩ =
         some ⟨some .drainZ,(v.1,v.2.1,some x),(SS_.mk [] [] xs [] [] [] [] [] [] oR_ []).k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hC_,
         tC_,iS_,cT_,osI]
       congr 1;rw [SS_.u2]
     exact eMo (eST hs (ih oR_ (v.1,v.2.1,some x))) (by simp)
 have hrevOut : ∀ (oR_ acc : List Bool) (v : SplitVar c),
     EvT stepS
       ⟨some .revOut,v,(SS_.mk [] [] [] [] [] [] [] [] [] oR_ acc).k_⟩
       (some ⟨none,(false,e0,none),(SS_.mk [] [] [] [] [] [] [] [] [] [] (oR_.reverse++acc)).k_⟩)
       (oR_.length+1):=by
   intro oR_
   induction oR_ with
   | nil =>
     intro acc v
     have hs : stepS ⟨some .revOut,v,(SS_.mk [] [] [] [] [] [] [] [] [] [] acc).k_⟩ =
         some ⟨none,(false,e0,none),(SS_.mk [] [] [] [] [] [] [] [] [] [] acc).k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hN_,
         tN_,iN_,cF_,osI]
       congr 1;rw [SS_.u9]
     simpa using eSt hs
   | cons x xs ih =>
     intro acc v
     have hs : stepS ⟨some .revOut,v,(SS_.mk [] [] [] [] [] [] [] [] [] (x::xs) acc).k_⟩ =
         some ⟨some .revOut,(v.1,v.2.1,some x),(SS_.mk [] [] [] [] [] [] [] [] [] xs (x::acc)).k_⟩ := by
       simp only [stepS,TM2.step,spP_,stepAux,SS_.k_,hC_,
         tC_,iS_,cT_,gD_,osI]
       congr 1;rw [SS_.u9,SS_.u10];rfl
     have hr : (x::xs).reverse++acc=xs.reverse++(x::acc):=by simp
     rw [hr]
     exact eMo (eST hs (ih (x::acc) (v.1,v.2.1,some x))) (by simp)
 have hsplitLen : ∀ (t ℓ : ℕ) (z : List Bool),
     (encB (spB t ℓ z)).length ≤ t * (2 * ℓ + 1):=by
   intro t
   induction t with
   | zero=>intro ℓ z;simp [spB,encB]
   | succ t ih =>
     intro ℓ z
     simp only [spB,encB,mC_,List.flatten_cons,lA_,
       lDl]
     have h1 : (z.take ℓ).length ≤ ℓ := List.length_take_le ℓ z
     have h2:=ih ℓ (z.drop ℓ)
     simp only [encB] at h2
     have h3 : (t+1) * (2 * ℓ + 1)=t * (2 * ℓ + 1)+(2 * ℓ + 1):=by ring
     omega
 let Tpoly : Polynomial ℕ :=
   (Polynomial.X+Polynomial.C 1) *
     (Polynomial.C (c+2) * ((Polynomial.C (2 ^ (c+2)) * Polynomial.X+Polynomial.C 2) *
       (Polynomial.C 3 * Polynomial.X+Polynomial.C 6)+Polynomial.C 3) +
      Polynomial.C 2 * Polynomial.X+Polynomial.C 4) +
   Polynomial.C (c+1) * ((Polynomial.X+Polynomial.C 1) * (Polynomial.C 3 * Polynomial.X+Polynomial.C 3)+Polynomial.C 3) +
   Polynomial.C (2 ^ (c+2)+15) * Polynomial.X+Polynomial.C 20
 refine ⟨{
   tm:={
     K:=Fin 11
     k₀ := 0
     k₁ := 10
     Γ := fun _=>Bool
     Λ := SL_
     main := .copyIn
     σ := SplitVar c
     initialState:=(false,e0,none)
     m:=spP_ c
   }
   inputAlphabet:=Equiv.refl Bool
   outputAlphabet:=Equiv.refl Bool
   time:=Tpoly
   outputsFun:=fun z=>by
     let ℓ := ell c z.length
     let t:=blkCount c z.length
     have h1:=hcopyIn z [] 0 (false,e0,none)
     simp only [aN_,add_zero] at h1
     have h2:=hrevZ z.reverse [] z.length (false,e0,none)
     simp only [rR_,aN_,lR_] at h2
     have h3:=hsearch ℓ 0 z (by simp [ℓ])
     let st3 : SS_:=SS_.mk [] [] z [] [] (rep ℓ true) [] [true] [] [] []
     have h4:=hpowLoop true (c+1) 0 ℓ (by simp) st3 none rfl rfl rfl rfl
     simp only [↓reduceIte,ite_self] at h4
     have h5:=hemitOuter t ℓ z [] (true,⟨c+1,by omega⟩,none)
     simp only [aN_] at h5
     have h6:=hdrainCand (z.drop (t * ℓ)) (rep ℓ true) (splitForG c z).reverse (true,⟨c+1,by omega⟩,none)
     have h7:=hdrainZ (z.drop (t * ℓ)) (splitForG c z).reverse (true,⟨c+1,by omega⟩,none)
     have h8:=hrevOut (splitForG c z).reverse [] (true,⟨c+1,by omega⟩,none)
     simp only [rR_,aN_,lR_] at h8
     have hell_le : ℓ ≤ z.length:=ell_le c z.length
     have ht_le : t ≤ z.length:=blkCount_le c z.length
     have htl_le : t * ℓ ≤ z.length:=blkCount_mul_ell_le c z.length
     have hout_le : (splitForG c z).length ≤ 3 * z.length:=by
       have h:=hsplitLen t ℓ z
       have : t * (2 * ℓ + 1)=2 * (t * ℓ)+t:=by ring
       change (encB (spB t ℓ z)).length ≤ 3 * z.length
       omega
     have hpow4_le : (c+1) * ((ℓ ^ (c+1)+1) * (3 * ℓ + 3)+3)+1 ≤
         (c+1) * ((z.length+1) * (3 * z.length+3)+3)+1:=by
       have ht' : ℓ ^ (c+1) ≤ z.length:=ht_le
       have hmul : (ℓ ^ (c+1)+1) * (3 * ℓ + 3) ≤ (z.length+1) * (3 * z.length+3) :=
         Nat.mul_le_mul (by omega) (by omega)
       exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmul _)) 1
     have hsearch_le : (ℓ + 1) * ((c+2) * ((2 ^ (c+2) * z.length+2) * (3 * z.length+6)+3)+2 * z.length+4) ≤
         (z.length+1) * ((c+2) * ((2 ^ (c+2) * z.length+2) * (3 * z.length+6)+3)+2 * z.length+4) :=
       Nat.mul_le_mul_right _ (by omega)
     have hemit_le : t * (2 * ℓ + 3)+1 ≤ 5 * z.length+1:=by
       have : t * (2 * ℓ + 3)=2 * (t * ℓ)+3 * t:=by ring
       omega
     have hdrop_le : (z.drop (t * ℓ)).length ≤ z.length:=by simp
     have hT : Tpoly.eval z.length =
         (z.length+1) * ((c+2) * ((2 ^ (c+2) * z.length+2) * (3 * z.length+6)+3)+2 * z.length+4) +
         (c+1) * ((z.length+1) * (3 * z.length+3)+3) +
         (2 ^ (c+2)+15) * z.length+20:=by
       simp [Tpoly]
     have hcand_len : (rep ℓ true).length = ℓ := lP_
     have hmul_c : (2 ^ (c+2)+15) * z.length=2 ^ (c+2) * z.length+15 * z.length:=by ring
     have hall:=eCh (m:=Tpoly.eval z.length)
       (eAp (eAp (eAp (eAp (eAp (eAp h1 h2) h3) h4) h5) h6) h7)
       h8 (by omega)
     refine ⟨⟨hall.steps,?_⟩,hall.steps_le_m⟩
     have hinit : initList {
           K:=Fin 11
           k₀ := 0
           k₁ := 10
           Γ := fun _=>Bool
           Λ := SL_
           main := .copyIn
           σ := SplitVar c
           initialState:=(false,e0,none)
           m:=spP_ c
         } (List.map (Equiv.refl Bool).invFun z) =
         ⟨some .copyIn,(false,e0,none),
           (SS_.mk z [] [] [] [] [] [] [] [] [] []).k_⟩ := by
       unfold initList
       congr 1;funext k;fin_cases k <;> simp [SS_.k_]
     have hhalt : Option.map (haltList {
           K:=Fin 11
           k₀ := 0
           k₁ := 10
           Γ := fun _=>Bool
           Λ := SL_
           main := .copyIn
           σ := SplitVar c
           initialState:=(false,e0,none)
           m:=spP_ c
         }) (some (List.map (Equiv.refl Bool).invFun (splitForG c z))) =
         some ⟨none,(false,e0,none),
           (SS_.mk [] [] [] [] [] [] [] [] [] [] (splitForG c z)).k_⟩ := by
       simp only [mS_];congr 1
       unfold haltList
       congr 1;funext k;fin_cases k <;> simp [SS_.k_]
     exact Eq.trans (congrArg (fun c' => (flip bind stepS)^[hall.steps] (some c')) hinit)
       (Eq.trans hall.evals_in_steps hhalt.symm)
 }⟩
lemma yaoG_polyTime (c : ℕ) {f : List Bool → List Bool}
  (hf : Nonempty (TM2ComputableInPolyTime id id f)) :
  Nonempty (TM2ComputableInPolyTime id id (yaoG c f)):=by
 rcases hf with ⟨Mf⟩
 obtain ⟨Msplit⟩ := splitForG_polyTime c
 obtain ⟨Mmap⟩ := tm2_mapBlocks Mf
 rw [yaoG_eq_comp c f]
 exact tm2_comp Msplit Mmap
noncomputable def polyL (c : ℕ) : Polynomial ℕ := Polynomial.X ^ (c+2)
noncomputable def polyU (c : ℕ) : Polynomial ℕ := (Polynomial.X+1) ^ (c+2)
noncomputable def polyDiff (c : ℕ) : Polynomial ℕ :=
 ∑ j ∈ Finset.range (c+2),Polynomial.C ((c+2).choose j) * Polynomial.X ^ j
noncomputable def polyT (c : ℕ) : Polynomial ℕ := Polynomial.X ^ (c+1)
noncomputable def polyS (c k : ℕ) : Polynomial ℕ :=
 Polynomial.C 2 * polyT c * (polyU c) ^ k * (Polynomial.C c * Polynomial.X+Polynomial.C 2)
noncomputable def polyCoinsU (c : ℕ) (coins : Polynomial ℕ) : Polynomial ℕ :=
 coins.comp (polyU c)
noncomputable def coinsF (c k : ℕ) (coins : Polynomial ℕ) : Polynomial ℕ :=
 polyS c k * (polyL c+polyCoinsU c coins)
lemma polyL_add_polyDiff (c ℓ : ℕ) :
  (polyL c).eval ℓ + (polyDiff c).eval ℓ = (polyU c).eval ℓ := by
 simp only [polyL,polyU,polyDiff,eval_pow,eval_add,
  eval_X,eval_one,Polynomial.eval_finsetSum,
  eval_mul,eval_C]
 rw [add_pow,Finset.sum_range_succ (n:=c+2)]
 simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_id]
 rw [Nat.add_comm]
 congr 1
 refine Finset.sum_congr rfl fun i _=>Nat.mul_comm _ _
noncomputable def pTb_ (c k : ℕ) (coins : Polynomial ℕ) : Fin 6 → Polynomial ℕ
 | ⟨0,_⟩ => polyL c
 | ⟨1,_⟩ => polyDiff c
 | ⟨2,_⟩ => polyT c
 | ⟨3,_⟩ => polyS c k
 | ⟨4,_⟩ => polyCoinsU c coins
 | ⟨5,_⟩ => coins
noncomputable def pDm_ (c k : ℕ) (coins : Polynomial ℕ) : ℕ :=
 Finset.univ.sup fun i : Fin 6=>(pTb_ c k coins i).natDegree
lemma natDegree_le_polyDmax (c k : ℕ) (coins : Polynomial ℕ) (i : Fin 6) :
  (pTb_ c k coins i).natDegree ≤ pDm_ c k coins :=
 Finset.le_sup (f:=fun j : Fin 6=>(pTb_ c k coins j).natDegree) (Finset.mem_univ i)
def hD_ (p : Polynomial ℕ) (D m : ℕ) : ℕ → ℕ
 | 0=>0
 | r+1=>hD_ p D m r * m+p.coeff (D - r)
lemma hornerD_eq_sum (p : Polynomial ℕ) (D m : ℕ) :
  ∀ r ≤ D+1,hD_ p D m r = ∑ i ∈ Finset.range r,p.coeff (D+1 - r+i) * m ^ i:=by
 intro r
 induction r with
 | zero=>intro _;simp [hD_]
 | succ r ih =>
  intro hr
  simp only [hD_,ih (by omega),Finset.sum_mul,Finset.sum_range_succ']
  have h0 : D+1 - (r+1)+0=D - r:=by omega
  rw [h0,pow_zero,mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : D+1 - r+i=D+1 - (r+1)+(i+1):=by omega
  rw [h1,mul_assoc,← pow_succ]
lemma hornerD_eval (p : Polynomial ℕ) (D m : ℕ) (hD : p.natDegree ≤ D) :
  hD_ p D m (D+1)=p.eval m:=by
 rw [hornerD_eq_sum p D m (D+1) le_rfl]
 rw [Polynomial.eval_eq_sum_range' (n:=D+1) (by omega)]
 refine Finset.sum_congr rfl fun i _ => ?_
 simp
lemma hornerD_le_eval_succ (p : Polynomial ℕ) (D m : ℕ) (hD : p.natDegree ≤ D) :
  ∀ r ≤ D+1,hD_ p D m r ≤ p.eval (m+1):=by
 have hmono : ∀ a b,a ≤ b → ∀ r,hD_ p D a r ≤ hD_ p D b r:=by
  intro a b hab r
  induction r with
  | zero=>simp [hD_]
  | succ r ih=>simp only [hD_];exact Nat.add_le_add_right (Nat.mul_le_mul ih hab) _
 have hinc : ∀ r,hD_ p D (m+1) r ≤ hD_ p D (m+1) (r+1):=by
  intro r
  simp only [hD_]
  have h1 : hD_ p D (m+1) r ≤ hD_ p D (m+1) r * (m+1) :=
   Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
  omega
 have hle_step : ∀ r₁ r₂,r₁ ≤ r₂ → hD_ p D (m+1) r₁ ≤ hD_ p D (m+1) r₂ := by
  intro r₁ r₂ h
  induction h with
  | refl=>exact le_rfl
  | step _ ih=>exact ih.trans (hinc _)
 intro r hr
 calc hD_ p D m r ≤ hD_ p D (m+1) r:=hmono m (m+1) (Nat.le_succ m) r
  _ ≤ hD_ p D (m+1) (D+1):=hle_step r (D+1) hr
  _=p.eval (m+1):=hornerD_eval p D (m+1) hD
def pM_ {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) (x : Γ k) :
  ℕ → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
 | 0,q=>q
 | n+1,q => .push k (fun _=>x) (pM_ k x n q)
lemma sPM_ {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
   (k : K) (x : Γ k) (n : ℕ) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k,List (Γ k)) :
   stepAux (pM_ k x n q) v S =
     stepAux q v (update S k (rep n x++S k)):=by
 induction n generalizing S with
 | zero=>simp [pM_,Function.update_eq_self]
 | succ n ih =>
   simp only [pM_,stepAux]
   rw [ih]
   congr 1
   funext k'
   by_cases h : k' = k
   · subst h;simp [update,List.replicate_succ']
   · simp [update,h]
def tPd_ : ℕ → List Bool → List Bool × List Bool
 | 0,r=>([],r)
 | m+1,[]=>let p:=tPd_ m [];(false::p.1,p.2)
 | m+1,b::rs=>let p:=tPd_ m rs;(b::p.1,p.2)
lemma takePad_length (m : ℕ) (r : List Bool) : (tPd_ m r).1.length=m:=by
 induction m generalizing r with
 | zero=>rfl
 | succ m ih=>cases r <;> simp [tPd_,ih]
lemma takePad_snd (m : ℕ) (r : List Bool) : (tPd_ m r).2=r.drop m:=by
 induction m generalizing r with
 | zero=>simp [tPd_]
 | succ m ih=>cases r <;> simp [tPd_,ih]
def sBP_ : ℕ → ℕ → List Bool → List (List Bool) × List Bool
 | 0,_,r=>([],r)
 | t+1,ℓ,r =>
  let p:=tPd_ ℓ r
  let q:=sBP_ t ℓ p.2
  (p.1::q.1,q.2)
def sTr_ : ℕ → ℕ → ℕ → ℕ → List Bool → List (List (List Bool) × List Bool)
 | 0,_,_,_,_=>[]
 | S+1,t,ℓ,cu,r =>
  let p:=sBP_ t ℓ r
  let q:=tPd_ cu p.2
  (p.1,q.1)::sTr_ S t ℓ cu q.2
def pBk_ (coins : Polynomial ℕ) (n : ℕ) : ℕ → List (List Bool)
 | 0=>[]
 | d+1=>[false::rp n,false::rp (coins.eval n)] ++
   pBk_ coins (n+1) d
lemma pairBlocks_eq_flatMap (coins : Polynomial ℕ) (L D : ℕ) :
  pBk_ coins L D =
   (List.range D).flatMap (fun d=>[false::rp (L+d),false::rep (coins.eval (L+d)) true]):=by
 induction D generalizing L with
 | zero=>rfl
 | succ D ih =>
  rw [pBk_,List.range_succ_eq_map,List.flatMap_cons,ih (L+1)]
  simp only [Nat.add_zero,List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun d _ => ?_
  have : L+1+d=L+(d+1):=by omega
  rw [this]
noncomputable def iPr_ (c k : ℕ) (coins : Polynomial ℕ) (p : ℕ × List Bool × List Bool) :
   List Bool :=
 match p.1 with
 | 0=>[]
 | ℓ' + 1 =>
   let ℓ := ℓ' + 1
   let L:=(polyL c).eval ℓ
   let D:=(polyDiff c).eval ℓ
   let t:=(polyT c).eval ℓ
   let S:=(polyS c k).eval ℓ
   let cu:=(polyCoinsU c coins).eval ℓ
   let hdr:=[false::rep ℓ true,false::rp t,false::p.2.1,false::rp D]
   let pairs:=pBk_ coins L D
   let trials:=(sTr_ S t ℓ cu p.2.2).flatMap fun q=>q.1.map (true :: ·)++[false::q.2]
   encB (hdr++pairs++trials)
inductive PL_ (Dmax : ℕ)
 | parseEll | parseY | revY | parseR | revR | checkEll
 | drainZeroY | drainZeroR
 | emitCopyEll | restEllForPoly
 | polyAdd (which : Fin 6) (j : Fin (Dmax+1))
 | mulOuter | mulInner | mulRest | mulMove
 | startEmitT | emitMoveT | emitY
 | startEmitD | emitMoveD
 | moveL | drainArgToPairs
 | pairLoop | emitCopyN | restNForCoins | startEmitCN | emitDrainCN | drainArgIncN
 | drainN | copyEllForS | restEllForS
 | moveS | moveCU | drainArgToTrials
 | trialLoop | copyTForBlk | restTForBlk
 | blkLoop | emitX | restEllBlk | emitRG | restCU
 | drainEndEll | drainEndT | drainEndCU | drainEndR | revOut
deriving DecidableEq
def prepLabelEquiv (Dmax : ℕ) :
   PL_ Dmax ≃ (Fin 6 × Fin (Dmax+1)) ⊕ Fin 46 where
 toFun
   | .polyAdd w j=>inl (w,j)
   | .parseEll=>inr 0 | .parseY=>inr 1 | .revY=>inr 2 | .parseR=>inr 3
   | .revR=>inr 4 | .checkEll=>inr 5 | .drainZeroY=>inr 6 | .drainZeroR=>inr 7
   | .emitCopyEll=>inr 8 | .restEllForPoly=>inr 9
   | .mulOuter=>inr 10 | .mulInner=>inr 11 | .mulRest=>inr 12 | .mulMove=>inr 13
   | .startEmitT=>inr 14 | .emitMoveT=>inr 15 | .emitY=>inr 16
   | .startEmitD=>inr 17 | .emitMoveD=>inr 18
   | .moveL=>inr 19 | .drainArgToPairs=>inr 20
   | .pairLoop=>inr 21 | .emitCopyN=>inr 22 | .restNForCoins=>inr 23
   | .startEmitCN=>inr 24 | .emitDrainCN=>inr 25 | .drainArgIncN=>inr 26
   | .drainN=>inr 27 | .copyEllForS=>inr 28 | .restEllForS=>inr 29
   | .moveS=>inr 30 | .moveCU=>inr 31 | .drainArgToTrials=>inr 32
   | .trialLoop=>inr 33 | .copyTForBlk=>inr 34 | .restTForBlk=>inr 35
   | .blkLoop=>inr 36 | .emitX=>inr 37 | .restEllBlk=>inr 38
   | .emitRG=>inr 39 | .restCU=>inr 40
   | .drainEndEll=>inr 41 | .drainEndT=>inr 42 | .drainEndCU=>inr 43
   | .drainEndR=>inr 44 | .revOut=>inr 45
 invFun
   | inl (w,j) => .polyAdd w j
   | inr x=>match x.val with
     | 0 => .parseEll | 1 => .parseY | 2 => .revY | 3 => .parseR
     | 4 => .revR | 5 => .checkEll | 6 => .drainZeroY | 7 => .drainZeroR
     | 8 => .emitCopyEll | 9 => .restEllForPoly
     | 10 => .mulOuter | 11 => .mulInner | 12 => .mulRest | 13 => .mulMove
     | 14 => .startEmitT | 15 => .emitMoveT | 16 => .emitY
     | 17 => .startEmitD | 18 => .emitMoveD
     | 19 => .moveL | 20 => .drainArgToPairs
     | 21 => .pairLoop | 22 => .emitCopyN | 23 => .restNForCoins
     | 24 => .startEmitCN | 25 => .emitDrainCN | 26 => .drainArgIncN
     | 27 => .drainN | 28 => .copyEllForS | 29 => .restEllForS
     | 30 => .moveS | 31 => .moveCU | 32 => .drainArgToTrials
     | 33 => .trialLoop | 34 => .copyTForBlk | 35 => .restTForBlk
     | 36 => .blkLoop | 37 => .emitX | 38 => .restEllBlk
     | 39 => .emitRG | 40 => .restCU
     | 41 => .drainEndEll | 42 => .drainEndT | 43 => .drainEndCU
     | 44 => .drainEndR | _ => .revOut
 left_inv x:=by cases x <;> rfl
 right_inv x:=by
   rcases x with ⟨w,j⟩ | x
   · rfl
   · fin_cases x <;> rfl
instance (Dmax : ℕ) : Fintype (PL_ Dmax) :=
 Fintype.ofEquiv _ (prepLabelEquiv Dmax).symm
abbrev prepΓ : Fin 14 → Type
 | ⟨0,_⟩ => Option Bool
 | _=>Bool
structure PS where
 inp : List (Option Bool)
 eS_ : List Bool
 yS_ : List Bool
 rk_ : List Bool
 tS_ : List Bool
 nS_ : List Bool
 rSk_ : List Bool
 uS_ : List Bool
 aS_ : List Bool
 aT_ : List Bool
 acc : List Bool
 prod : List Bool
 oR_ : List Bool
 out : List Bool
def PS.k_ (st : PS) : ∀ k : Fin 14,List (prepΓ k)
 | ⟨0,_⟩ => st.inp | ⟨1,_⟩ => st.eS_ | ⟨2,_⟩ => st.yS_ | ⟨3,_⟩ => st.rk_
 | ⟨4,_⟩ => st.tS_ | ⟨5,_⟩ => st.nS_ | ⟨6,_⟩ => st.rSk_ | ⟨7,_⟩ => st.uS_
 | ⟨8,_⟩ => st.aS_ | ⟨9,_⟩ => st.aT_ | ⟨10,_⟩ => st.acc | ⟨11,_⟩ => st.prod
 | ⟨12,_⟩ => st.oR_ | ⟨13,_⟩ => st.out
lemma PS.u0 (st : PS) (v : List (Option Bool)) : update st.k_ 0 v={ st with inp:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma PS.u1 (st : PS) (v : List Bool) : update st.k_ 1 v={ st with eS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma PS.u2 (st : PS) (v : List Bool) : update st.k_ 2 v={ st with yS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma PS.u3 (st : PS) (v : List Bool) : update st.k_ 3 v={ st with rk_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma PS.u4 (st : PS) (v : List Bool) : update st.k_ 4 v={ st with tS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma PS.u5 (st : PS) (v : List Bool) : update st.k_ 5 v={ st with nS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma PS.u6 (st : PS) (v : List Bool) : update st.k_ 6 v={ st with rSk_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma PS.u7 (st : PS) (v : List Bool) : update st.k_ 7 v={ st with uS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma PS.u8 (st : PS) (v : List Bool) : update st.k_ 8 v={ st with aS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma PS.u9 (st : PS) (v : List Bool) : update st.k_ 9 v={ st with aT_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma PS.u10 (st : PS) (v : List Bool) : update st.k_ 10 v={ st with acc:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma PS.u11 (st : PS) (v : List Bool) : update st.k_ 11 v={ st with prod:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma PS.u12 (st : PS) (v : List Bool) : update st.k_ 12 v={ st with oR_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma PS.u13 (st : PS) (v : List Bool) : update st.k_ 13 v={ st with out:=v }.k_:=by funext k;fin_cases k <;> rfl
abbrev PrepVar (Dmax : ℕ):=Fin 6 × Fin (Dmax+1) × Option (Option Bool)
def afterPoly {Dmax : ℕ} : Fin 6 → PL_ Dmax
 | ⟨0,_⟩ => .moveL
 | ⟨1,_⟩ => .startEmitD
 | ⟨2,_⟩ => .startEmitT
 | ⟨3,_⟩ => .moveS
 | ⟨4,_⟩ => .moveCU
 | ⟨5,_⟩ => .startEmitCN
noncomputable def pP (c k : ℕ) (coins : Polynomial ℕ) :
  PL_ (pDm_ c k coins) →
   TM2.Stmt prepΓ (PL_ (pDm_ c k coins)) (PrepVar (pDm_ c k coins))
 | .parseEll =>
  pop 0 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>match s.2.2 with | some (some _)=>true | _=>false)
    (push 1 (fun _=>true)<|goto (fun _ => .parseEll))
    (goto (fun _ => .parseY))
 | .parseY =>
  pop 0 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>match s.2.2 with | some (some _)=>true | _=>false)
    (push 9 (fun s=>(s.2.2.getD none).getD false)<|goto (fun _ => .parseY))
    (goto (fun _ => .revY))
 | .revY =>
  pop 9 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 2 (fun s=>(s.2.2.getD none).getD false)<|goto (fun _ => .revY))
    (goto (fun _ => .parseR))
 | .parseR =>
  pop 0 (fun s o=>(s.1,s.2.1,o)) <|
   branch (fun s=>match s.2.2 with | some (some _)=>true | _=>false)
    (push 9 (fun s=>(s.2.2.getD none).getD false)<|goto (fun _ => .parseR))
    (goto (fun _ => .revR))
 | .revR =>
  pop 9 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 3 (fun s=>(s.2.2.getD none).getD false)<|goto (fun _ => .revR))
    (goto (fun _ => .checkEll))
 | .checkEll =>
  peek 1 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 12 (fun _=>true)<|push 12 (fun _=>false)<|goto (fun _ => .emitCopyEll))
    (goto (fun _ => .drainZeroY))
 | .drainZeroY =>
  pop 2 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .drainZeroY)) (goto (fun _ => .drainZeroR))
 | .drainZeroR =>
  pop 3 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .drainZeroR))
    (load (fun _=>(0,⟨0,Nat.succ_pos _⟩,none)) halt)
 | .emitCopyEll =>
  pop 1 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 9 (fun _=>true)<|push 8 (fun _=>true) <|
     push 12 (fun _=>true)<|push 12 (fun _=>true)<|goto (fun _ => .emitCopyEll))
    (push 12 (fun _=>false)<|goto (fun _ => .restEllForPoly))
 | .restEllForPoly =>
  pop 9 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 1 (fun _=>true)<|goto (fun _ => .restEllForPoly))
    (goto (fun _ => .polyAdd 2 ⟨0,Nat.succ_pos _⟩))
 | .polyAdd w j =>
  pM_ 10 true ((pTb_ c k coins w).coeff (pDm_ c k coins - j.val)) <|
   if h : j.val < pDm_ c k coins then
    load (fun _=>(w,⟨j.val+1,by omega⟩,none))<|goto (fun _ => .mulOuter)
   else
    goto (fun _=>afterPoly w)
 | .mulOuter =>
  pop 10 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .mulInner)) (goto (fun _ => .mulMove))
 | .mulInner =>
  pop 8 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 9 (fun _=>true)<|push 11 (fun _=>true)<|goto (fun _ => .mulInner))
    (goto (fun _ => .mulRest))
 | .mulRest =>
  pop 9 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 8 (fun _=>true)<|goto (fun _ => .mulRest))
    (goto (fun _ => .mulOuter))
 | .mulMove =>
  pop 11 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 10 (fun _=>true)<|goto (fun _ => .mulMove))
    (goto (fun s => .polyAdd s.1 s.2.1))
 | .startEmitT =>
  push 12 (fun _=>true)<|push 12 (fun _=>false)<|goto (fun _ => .emitMoveT)
 | .emitMoveT =>
  pop 10 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 4 (fun _=>true)<|push 12 (fun _=>true)<|push 12 (fun _=>true)<|goto (fun _ => .emitMoveT))
    (push 12 (fun _=>false)<|push 12 (fun _=>true)<|push 12 (fun _=>false)<|goto (fun _ => .emitY))
 | .emitY =>
  pop 2 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 12 (fun _=>true)<|push 12 (fun s=>(s.2.2.getD none).getD false)<|goto (fun _ => .emitY))
    (push 12 (fun _=>false)<|goto (fun _ => .polyAdd 1 ⟨0,Nat.succ_pos _⟩))
 | .startEmitD =>
  push 12 (fun _=>true)<|push 12 (fun _=>false)<|goto (fun _ => .emitMoveD)
 | .emitMoveD =>
  pop 10 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 6 (fun _=>true)<|push 12 (fun _=>true)<|push 12 (fun _=>true)<|goto (fun _ => .emitMoveD))
    (push 12 (fun _=>false)<|goto (fun _ => .polyAdd 0 ⟨0,Nat.succ_pos _⟩))
 | .moveL =>
  pop 10 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 5 (fun _=>true)<|goto (fun _ => .moveL))
    (goto (fun _ => .drainArgToPairs))
 | .drainArgToPairs =>
  pop 8 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .drainArgToPairs)) (goto (fun _ => .pairLoop))
 | .pairLoop =>
  pop 6 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 12 (fun _=>true)<|push 12 (fun _=>false)<|goto (fun _ => .emitCopyN))
    (goto (fun _ => .drainN))
 | .emitCopyN =>
  pop 5 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 9 (fun _=>true)<|push 8 (fun _=>true) <|
     push 12 (fun _=>true)<|push 12 (fun _=>true)<|goto (fun _ => .emitCopyN))
    (push 12 (fun _=>false)<|goto (fun _ => .restNForCoins))
 | .restNForCoins =>
  pop 9 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 5 (fun _=>true)<|goto (fun _ => .restNForCoins))
    (goto (fun _ => .polyAdd 5 ⟨0,Nat.succ_pos _⟩))
 | .startEmitCN =>
  push 12 (fun _=>true)<|push 12 (fun _=>false)<|goto (fun _ => .emitDrainCN)
 | .emitDrainCN =>
  pop 10 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 12 (fun _=>true)<|push 12 (fun _=>true)<|goto (fun _ => .emitDrainCN))
    (push 12 (fun _=>false)<|goto (fun _ => .drainArgIncN))
 | .drainArgIncN =>
  pop 8 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (goto (fun _ => .drainArgIncN))
    (push 5 (fun _=>true)<|goto (fun _ => .pairLoop))
 | .drainN =>
  pop 5 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .drainN)) (goto (fun _ => .copyEllForS))
 | .copyEllForS =>
  pop 1 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 9 (fun _=>true)<|push 8 (fun _=>true)<|goto (fun _ => .copyEllForS))
    (goto (fun _ => .restEllForS))
 | .restEllForS =>
  pop 9 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 1 (fun _=>true)<|goto (fun _ => .restEllForS))
    (goto (fun _ => .polyAdd 3 ⟨0,Nat.succ_pos _⟩))
 | .moveS =>
  pop 10 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 6 (fun _=>true)<|goto (fun _ => .moveS))
    (goto (fun _ => .polyAdd 4 ⟨0,Nat.succ_pos _⟩))
 | .moveCU =>
  pop 10 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 7 (fun _=>true)<|goto (fun _ => .moveCU))
    (goto (fun _ => .drainArgToTrials))
 | .drainArgToTrials =>
  pop 8 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .drainArgToTrials)) (goto (fun _ => .trialLoop))
 | .trialLoop =>
  pop 6 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .copyTForBlk)) (goto (fun _ => .drainEndEll))
 | .copyTForBlk =>
  pop 4 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 9 (fun _=>true)<|push 8 (fun _=>true)<|goto (fun _ => .copyTForBlk))
    (goto (fun _ => .restTForBlk))
 | .restTForBlk =>
  pop 9 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 4 (fun _=>true)<|goto (fun _ => .restTForBlk))
    (goto (fun _ => .blkLoop))
 | .blkLoop =>
  pop 8 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 12 (fun _=>true)<|push 12 (fun _=>true)<|goto (fun _ => .emitX))
    (push 12 (fun _=>true)<|push 12 (fun _=>false)<|goto (fun _ => .emitRG))
 | .emitX =>
  pop 1 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 9 (fun _=>true) <|
     pop 3 (fun s o=>(s.1,s.2.1,o.map some)) <|
      push 12 (fun _=>true)<|push 12 (fun s=>(s.2.2.getD none).getD false)<|goto (fun _ => .emitX))
    (push 12 (fun _=>false)<|goto (fun _ => .restEllBlk))
 | .restEllBlk =>
  pop 9 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 1 (fun _=>true)<|goto (fun _ => .restEllBlk))
    (goto (fun _ => .blkLoop))
 | .emitRG =>
  pop 7 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 9 (fun _=>true) <|
     pop 3 (fun s o=>(s.1,s.2.1,o.map some)) <|
      push 12 (fun _=>true)<|push 12 (fun s=>(s.2.2.getD none).getD false)<|goto (fun _ => .emitRG))
    (push 12 (fun _=>false)<|goto (fun _ => .restCU))
 | .restCU =>
  pop 9 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 7 (fun _=>true)<|goto (fun _ => .restCU))
    (goto (fun _ => .trialLoop))
 | .drainEndEll =>
  pop 1 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .drainEndEll)) (goto (fun _ => .drainEndT))
 | .drainEndT =>
  pop 4 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .drainEndT)) (goto (fun _ => .drainEndCU))
 | .drainEndCU =>
  pop 7 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .drainEndCU)) (goto (fun _ => .drainEndR))
 | .drainEndR =>
  pop 3 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome) (goto (fun _ => .drainEndR)) (goto (fun _ => .revOut))
 | .revOut =>
  pop 12 (fun s o=>(s.1,s.2.1,o.map some)) <|
   branch (fun s=>s.2.2.isSome)
    (push 13 (fun s=>(s.2.2.getD none).getD false)<|goto (fun _ => .revOut))
    (load (fun _=>(0,⟨0,Nat.succ_pos _⟩,none)) halt)
lemma dRT (n : ℕ) (acc : List Bool) :
  (delimit (rp (n+1))).reverse++acc =
   (delimit (rp n)).reverse++(true::true::acc):=by
 simp [rp,rS_,dRC]
lemma tm2_invPrep (c k : ℕ) (coins : Polynomial ℕ) :
   Nonempty (TM2ComputableInPolyTime yaoEnc id (iPr_ c k coins)):=by
 let Dmax:=pDm_ c k coins
 let sP:=TM2.step (pP c k coins)
 let j0 : Fin (Dmax+1):=⟨0,Nat.succ_pos _⟩
 let v0 : PrepVar Dmax:=(0,j0,none)
 have hmulInner : ∀ (st : PS) (B K P : ℕ) (v : PrepVar Dmax),
     st.aS_=rp B → st.aT_=rp K → st.prod=rp P →
     EvT sP ⟨some .mulInner,v,st.k_⟩
       (some ⟨some .mulRest,(v.1,v.2.1,none),
         { st with aS_:=[],aT_:=rp (B+K),prod:=rp (B+P) }.k_⟩)
       (B+1):=by
   intro st B;induction B generalizing st with
   | zero =>
     intro K P v ha ht hp
     have hs : sP ⟨some .mulInner,v,st.k_⟩ =
         some ⟨some .mulRest,(v.1,v.2.1,none),{ st with aS_:=[],aT_:=rp K,prod:=rp P }.k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,ha,rZ_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u8];congr 1;cases st;simp_all
     simpa using eSt hs
   | succ B ih =>
     intro K P v ha ht hp
     let st' : PS:={ st with aS_:=rp B,aT_:=rp (K+1),prod:=rp (P+1) }
     have hs : sP ⟨some .mulInner,v,st.k_⟩ = some ⟨some .mulInner,(v.1,v.2.1,some (some true)),st'.k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,ha,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u8,PS.u9,PS.u11];congr 1;cases st;simp_all [st',PS.k_,rS_]
     have hrest:=ih st' (K+1) (P+1) (v.1,v.2.1,some (some true)) rfl rfl rfl
     have heq : { st' with aS_:=[],aT_:=rep (B+(K+1)) true,prod:=rep (B+(P+1)) true } =
         { st with aS_:=[],aT_:=rp (B+1+K),prod:=rp (B+1+P) }:=by
       cases st;simp only [st'];congr 1 <;> congr 1 <;> omega
     rw [heq] at hrest;exact eMo (eST hs hrest) (by omega)
 have hmulRest : ∀ (st : PS) (K B : ℕ) (v : PrepVar Dmax),
     st.aT_=rp K → st.aS_=rp B →
     EvT sP ⟨some .mulRest,v,st.k_⟩
       (some ⟨some .mulOuter,(v.1,v.2.1,none),{ st with aS_:=rp (K+B),aT_:=[] }.k_⟩)
       (K+1):=by
   intro st K;induction K generalizing st with
   | zero =>
     intro B v ht ha
     have hs : sP ⟨some .mulRest,v,st.k_⟩ =
         some ⟨some .mulOuter,(v.1,v.2.1,none),{ st with aS_:=rp B,aT_:=[] }.k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,ht,rZ_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u9];congr 1;cases st;simp_all
     simpa using eSt hs
   | succ K ih =>
     intro B v ht ha
     let st' : PS:={ st with aS_:=rp (B+1),aT_:=rp K }
     have hs : sP ⟨some .mulRest,v,st.k_⟩ = some ⟨some .mulRest,(v.1,v.2.1,some (some true)),st'.k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,ht,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u9,PS.u8];congr 1;cases st;simp_all [st',PS.k_,rS_]
     have hrest:=ih st' (B+1) (v.1,v.2.1,some (some true)) rfl rfl
     have heq : { st' with aS_:=rep (K+(B+1)) true,aT_:=[] } =
         { st with aS_:=rp (K+1+B),aT_:=[] }:=by
       cases st;simp only [st'];congr 1;congr 1;omega
     rw [heq] at hrest;exact eMo (eST hs hrest) (by omega)
 have hmulOuter : ∀ (st : PS) (A B P : ℕ) (v : PrepVar Dmax),
     st.acc=rp A → st.aS_=rp B →
     st.aT_=[] → st.prod=rp P →
     EvT sP ⟨some .mulOuter,v,st.k_⟩
       (some ⟨some .mulMove,(v.1,v.2.1,none),{ st with acc:=[],prod:=rp (A * B+P) }.k_⟩)
       (A * (2 * B+3)+1):=by
   intro st A;induction A generalizing st with
   | zero =>
     intro B P v hacc ha ht hp
     have hs : sP ⟨some .mulOuter,v,st.k_⟩ =
         some ⟨some .mulMove,(v.1,v.2.1,none),{ st with acc:=[],prod:=rp P }.k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hacc,rZ_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u10];congr 1;cases st;simp_all
     simpa using eSt hs
   | succ A ih =>
     intro B P v hacc ha ht hp
     let st1 : PS:={ st with acc:=rp A }
     have hs : sP ⟨some .mulOuter,v,st.k_⟩ = some ⟨some .mulInner,(v.1,v.2.1,some (some true)),st1.k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hacc,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u10]
     have h1:=hmulInner st1 B 0 P (v.1,v.2.1,some (some true)) ha ht hp
     simp only [add_zero] at h1
     let st2 : PS:={ st1 with aS_:=[],aT_:=rp B,prod:=rp (B+P) }
     have h2:=hmulRest st2 B 0 (v.1,v.2.1,none) rfl rfl
     simp only [add_zero] at h2
     let st3 : PS:={ st2 with aS_:=rp B,aT_:=[] }
     have h3:=ih st3 B (B+P) (v.1,v.2.1,none) rfl rfl rfl rfl
     have heq : { st3 with acc:=[],prod:=rep (A * B+(B+P)) true } =
         { st with acc:=[],prod:=rep ((A+1) * B+P) true }:=by
       have h1 : A * B+(B+P)=(A+1) * B+P:=by ring
       cases st;simp_all [st3,st2,st1]
     rw [heq] at h3
     exact eCh (eST hs (eAp h1 h2)) h3 (by ring_nf;omega)
 have hmulMove : ∀ (st : PS) (P A : ℕ) (v : PrepVar Dmax),
     st.prod=rp P → st.acc=rp A →
     EvT sP ⟨some .mulMove,v,st.k_⟩
       (some ⟨some (.polyAdd v.1 v.2.1),(v.1,v.2.1,none),{ st with acc:=rp (P+A),prod:=[] }.k_⟩)
       (P+1):=by
   intro st P;induction P generalizing st with
   | zero =>
     intro A v hp hacc
     have hs : sP ⟨some .mulMove,v,st.k_⟩ =
         some ⟨some (.polyAdd v.1 v.2.1),(v.1,v.2.1,none),{ st with acc:=rp A,prod:=[] }.k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hp,rZ_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u11];congr 1;cases st;simp_all
     simpa using eSt hs
   | succ P ih =>
     intro A v hp hacc
     let st' : PS:={ st with acc:=rp (A+1),prod:=rp P }
     have hs : sP ⟨some .mulMove,v,st.k_⟩ = some ⟨some .mulMove,(v.1,v.2.1,some (some true)),st'.k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hp,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u11,PS.u10];congr 1;cases st;simp_all [st',PS.k_,rS_]
     have hrest:=ih st' (A+1) (v.1,v.2.1,some (some true)) rfl rfl
     have heq : { st' with acc:=rep (P+(A+1)) true,prod:=[] } =
         { st with acc:=rp (P+1+A),prod:=[] }:=by
       cases st;simp only [st'];congr 1;congr 1;omega
     rw [heq] at hrest;exact eMo (eST hs hrest) (by omega)
 have hhornerLoop : ∀ (w : Fin 6) (rem j m : ℕ) (hj : j+rem=Dmax) (st : PS) (v : PrepVar Dmax),
     st.aS_=rp m → st.aT_=[] →
     st.acc=rep (hD_ (pTb_ c k coins w) Dmax m j * m) true → st.prod=[] →
     EvT sP
       ⟨some (.polyAdd w ⟨j,by omega⟩),v,st.k_⟩
       (some ⟨some (afterPoly w),if rem=0 then v else (w,⟨Dmax,by omega⟩,none),
         { st with acc:=rep ((pTb_ c k coins w).eval m) true }.k_⟩)
       (rem * ((pTb_ c k coins w).eval (m+1) * (3 * m+3)+3)+1):=by
   intro w rem;induction rem with
   | zero =>
     intro j m hj st v ha ht hacc hp
     have hjeq : j=Dmax:=by omega
     subst hjeq
     have hlt : ¬ (Dmax < Dmax):=lt_irrefl Dmax
     have heval : (pTb_ c k coins w).coeff (Dmax - Dmax)+hD_ (pTb_ c k coins w) Dmax m Dmax * m =
         (pTb_ c k coins w).eval m:=by
       rw [Nat.add_comm]
       exact hornerD_eval (pTb_ c k coins w) Dmax m (natDegree_le_polyDmax c k coins w)
     have hs : sP ⟨some (.polyAdd w ⟨Dmax,by omega⟩),v,st.k_⟩ =
         some ⟨some (afterPoly w),v,{ st with acc:=rep ((pTb_ c k coins w).eval m) true }.k_⟩ := by
       simp only [sP,TM2.step,pP,sPM_,show pDm_ c k coins=Dmax from rfl,dif_neg hlt,stepAux,osI]
       congr 1;rw [PS.u10];congr 1
       cases st;simp only [PS.k_] at hacc ⊢;rw [hacc,← List.replicate_add,heval]
     simpa using eSt hs
   | succ rem ih =>
     intro j m hj st v ha ht hacc hp
     have hlt : j < Dmax:=by omega
     let p:=pTb_ c k coins w
     let val:=hD_ p Dmax m (j+1)
     let st1 : PS:={ st with acc:=rp val }
     have hval_eq : p.coeff (Dmax - j)+hD_ p Dmax m j * m=val:=by
       dsimp [val,hD_];omega
     have hs : sP ⟨some (.polyAdd w ⟨j,by omega⟩),v,st.k_⟩ =
         some ⟨some .mulOuter,(w,⟨j+1,by omega⟩,none),st1.k_⟩ := by
       simp only [sP,TM2.step,pP,sPM_,show pDm_ c k coins=Dmax from rfl,dif_pos hlt,stepAux,osI]
       congr 1;rw [PS.u10];congr 1
       cases st;simp only [PS.k_] at hacc ⊢;rw [hacc,← List.replicate_add,hval_eq]
     have hmul:=hmulOuter st1 val m 0 (w,⟨j+1,by omega⟩,none) rfl ha ht hp
     simp only [add_zero] at hmul
     let st2 : PS:={ st1 with acc:=[],prod:=rp (val * m) }
     have hmov:=hmulMove st2 (val * m) 0 (w,⟨j+1,by omega⟩,none) rfl rfl
     simp only [add_zero] at hmov
     let st3 : PS:={ st2 with acc:=rp (val * m),prod:=[] }
     have hrest:=ih (j+1) m (by omega) st3 (w,⟨j+1,by omega⟩,none) ha ht rfl rfl
     have hst_end : { st3 with acc:=rp (p.eval m) }={ st with acc:=rp (p.eval m) }:=by
       cases st;simp_all [st3,st2,st1]
     have hv_end : (if rem=0 then (w,(⟨j+1,by omega⟩ : Fin (Dmax+1)),(none : Option (Option Bool)))
         else (w,⟨Dmax,by omega⟩,none))=(w,⟨Dmax,by omega⟩,none):=by
       split_ifs with h0
       · congr 2;ext;dsimp;omega
       · rfl
     rw [hst_end,hv_end] at hrest
     have hval_le : val ≤ p.eval (m+1) :=
       hornerD_le_eval_succ p Dmax m (natDegree_le_polyDmax c k coins w) (j+1) (by omega)
     have hstep_le : 1+(val * (2 * m+3)+1)+(val * m+1) ≤ p.eval (m+1) * (3 * m+3)+3:=by
       have h1 : val * (2 * m+3)+val * m=val * (3 * m+3):=by ring
       have h2 : val * (3 * m+3) ≤ p.eval (m+1) * (3 * m+3):=Nat.mul_le_mul_right _ hval_le
       omega
     have hdist : (rem+1) * (p.eval (m+1) * (3 * m+3)+3) =
         rem * (p.eval (m+1) * (3 * m+3)+3)+(p.eval (m+1) * (3 * m+3)+3):=by ring
     exact eCh (eST hs (eAp hmul hmov)) hrest (by dsimp [p] at hstep_le hdist ⊢;omega)
 have hevalPoly : ∀ (w : Fin 6) (m : ℕ) (st : PS) (v : PrepVar Dmax),
     st.aS_=rp m → st.aT_=[] → st.acc=[] → st.prod=[] →
     EvT sP
       ⟨some (.polyAdd w j0),v,st.k_⟩
       (some ⟨some (afterPoly w),if Dmax=0 then v else (w,⟨Dmax,by omega⟩,none),
         { st with acc:=rep ((pTb_ c k coins w).eval m) true }.k_⟩)
       (Dmax * ((pTb_ c k coins w).eval (m+1) * (3 * m+3)+3)+1):=by
   intro w m st v ha ht hacc hp
   exact hhornerLoop w Dmax 0 m (Nat.zero_add Dmax) st v ha ht (by simpa [hD_] using hacc) hp
 have hparseEll : ∀ (ℓ k : ℕ) (tail : List (Option Bool)) (v : PrepVar Dmax),
     EvT sP
       ⟨some .parseEll,v,(PS.mk (rep ℓ (some true)++none::tail) (rp k) [] [] [] [] [] [] [] [] [] [] [] []).k_⟩
       (some ⟨some .parseY,(v.1,v.2.1,some none),
         (PS.mk tail (rp (ℓ + k)) [] [] [] [] [] [] [] [] [] [] [] []).k_⟩)
       (ℓ + 1):=by
   intro ℓ;induction ℓ with
   | zero =>
     intro k tail v
     have hs : sP ⟨some .parseEll,v,(PS.mk (none::tail) (rp k) [] [] [] [] [] [] [] [] [] [] [] []).k_⟩ =
         some ⟨some .parseY,(v.1,v.2.1,some none),(PS.mk tail (rp k) [] [] [] [] [] [] [] [] [] [] [] []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hC_,tC_,cF_,osI]
       congr 1;rw [PS.u0]
     simpa using eSt hs
   | succ ℓ ih =>
     intro k tail v
     have hs : sP ⟨some .parseEll,v,(PS.mk (rep (ℓ + 1) (some true)++none::tail) (rp k) [] [] [] [] [] [] [] [] [] [] [] []).k_⟩ =
         some ⟨some .parseEll,(v.1,v.2.1,some (some true)),
           (PS.mk (rep ℓ (some true)++none::tail) (rp (k+1)) [] [] [] [] [] [] [] [] [] [] [] []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,cA_,hC_,tC_,cT_,osI]
       congr 1;rw [PS.u0,PS.u1];simp [PS.k_]
     have hadd : ℓ + 1+k = ℓ + (k+1):=by omega
     rw [hadd];exact eMo (eST hs (ih (k+1) tail (v.1,v.2.1,some (some true)))) (by omega)
 have hparseY : ∀ (y acc : List Bool) (ell : ℕ) (tail : List (Option Bool)) (v : PrepVar Dmax),
     EvT sP
       ⟨some .parseY,v,(PS.mk (y.map some++none::tail) (rp ell) [] [] [] [] [] [] [] acc [] [] [] []).k_⟩
       (some ⟨some .revY,(v.1,v.2.1,some none),
         (PS.mk tail (rp ell) [] [] [] [] [] [] [] (y.reverse++acc) [] [] [] []).k_⟩)
       (y.length+1):=by
   intro y;induction y with
   | nil =>
     intro acc ell tail v
     have hs : sP ⟨some .parseY,v,(PS.mk (none::tail) (rp ell) [] [] [] [] [] [] [] acc [] [] [] []).k_⟩ =
         some ⟨some .revY,(v.1,v.2.1,some none),(PS.mk tail (rp ell) [] [] [] [] [] [] [] acc [] [] [] []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hC_,tC_,cF_,osI]
       congr 1;rw [PS.u0]
     simpa using eSt hs
   | cons b ys ih =>
     intro acc ell tail v
     have hs : sP ⟨some .parseY,v,(PS.mk ((b::ys).map some++none::tail) (rp ell) [] [] [] [] [] [] [] acc [] [] [] []).k_⟩ =
         some ⟨some .parseY,(v.1,v.2.1,some (some b)),(PS.mk (ys.map some++none::tail) (rp ell) [] [] [] [] [] [] [] (b::acc) [] [] [] []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,mC_,cA_,hC_,tC_,cT_,gD_,osI]
       congr 1;rw [PS.u0,PS.u9];rfl
     have hr : (b::ys).reverse++acc=ys.reverse++(b::acc):=by simp
     rw [hr];exact eMo (eST hs (ih (b::acc) ell tail (v.1,v.2.1,some (some b)))) (by simp)
 have hrevY : ∀ (tmp y : List Bool) (ell : ℕ) (tail : List (Option Bool)) (v : PrepVar Dmax),
     EvT sP
       ⟨some .revY,v,(PS.mk tail (rp ell) y [] [] [] [] [] [] tmp [] [] [] []).k_⟩
       (some ⟨some .parseR,(v.1,v.2.1,none),(PS.mk tail (rp ell) (tmp.reverse++y) [] [] [] [] [] [] [] [] [] [] []).k_⟩)
       (tmp.length+1):=by
   intro tmp;induction tmp with
   | nil =>
     intro y ell tail v
     simpa using eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u9])
   | cons b bs ih =>
     intro y ell tail v
     have hs : sP ⟨some .revY,v,(PS.mk tail (rp ell) y [] [] [] [] [] [] (b::bs) [] [] [] []).k_⟩ =
         some ⟨some .revY,(v.1,v.2.1,some (some b)),(PS.mk tail (rp ell) (b::y) [] [] [] [] [] [] bs [] [] [] []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hC_,tC_,mS_,iS_,cT_,gD_,osI]
       congr 1;rw [PS.u9,PS.u2];rfl
     have hr : (b::bs).reverse++y=bs.reverse++(b::y):=by simp
     rw [hr];exact eMo (eST hs (ih (b::y) ell tail (v.1,v.2.1,some (some b)))) (by simp)
 have hparseR : ∀ (r acc y : List Bool) (ell : ℕ) (v : PrepVar Dmax),
     EvT sP
       ⟨some .parseR,v,(PS.mk (r.map some) (rp ell) y [] [] [] [] [] [] acc [] [] [] []).k_⟩
       (some ⟨some .revR,(v.1,v.2.1,none),(PS.mk [] (rp ell) y [] [] [] [] [] [] (r.reverse++acc) [] [] [] []).k_⟩)
       (r.length+1):=by
   intro r;induction r with
   | nil =>
     intro acc y ell v
     simpa using eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,cF_,osI];congr 1;rw [PS.u0])
   | cons b rs ih =>
     intro acc y ell v
     have hs : sP ⟨some .parseR,v,(PS.mk ((b::rs).map some) (rp ell) y [] [] [] [] [] [] acc [] [] [] []).k_⟩ =
         some ⟨some .parseR,(v.1,v.2.1,some (some b)),(PS.mk (rs.map some) (rp ell) y [] [] [] [] [] [] (b::acc) [] [] [] []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,mC_,hC_,tC_,cT_,gD_,osI]
       congr 1;rw [PS.u0,PS.u9];rfl
     have hr : (b::rs).reverse++acc=rs.reverse++(b::acc):=by simp
     rw [hr];exact eMo (eST hs (ih (b::acc) y ell (v.1,v.2.1,some (some b)))) (by simp)
 have hrevR : ∀ (tmp r y : List Bool) (ell : ℕ) (v : PrepVar Dmax),
     EvT sP
       ⟨some .revR,v,(PS.mk [] (rp ell) y r [] [] [] [] [] tmp [] [] [] []).k_⟩
       (some ⟨some .checkEll,(v.1,v.2.1,none),(PS.mk [] (rp ell) y (tmp.reverse++r) [] [] [] [] [] [] [] [] [] []).k_⟩)
       (tmp.length+1):=by
   intro tmp;induction tmp with
   | nil =>
     intro r y ell v
     simpa using eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u9])
   | cons b bs ih =>
     intro r y ell v
     have hs : sP ⟨some .revR,v,(PS.mk [] (rp ell) y r [] [] [] [] [] (b::bs) [] [] [] []).k_⟩ =
         some ⟨some .revR,(v.1,v.2.1,some (some b)),(PS.mk [] (rp ell) y (b::r) [] [] [] [] [] bs [] [] [] []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hC_,tC_,mS_,iS_,cT_,gD_,osI]
       congr 1;rw [PS.u9,PS.u3];rfl
     have hr : (b::bs).reverse++r=bs.reverse++(b::r):=by simp
     rw [hr];exact eMo (eST hs (ih (b::r) y ell (v.1,v.2.1,some (some b)))) (by simp)
 have hdrainZeroR : ∀ (r : List Bool) (v : PrepVar Dmax),
     EvT sP ⟨some .drainZeroR,v,(PS.mk [] [] [] r [] [] [] [] [] [] [] [] [] []).k_⟩
       (some ⟨none,v0,(PS.mk [] [] [] [] [] [] [] [] [] [] [] [] [] []).k_⟩) (r.length+1):=by
   intro r;induction r with
   | nil =>
     intro v
     exact eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u3])
   | cons x xs ih =>
     intro v
     have hs : sP ⟨some .drainZeroR,v,(PS.mk [] [] [] (x::xs) [] [] [] [] [] [] [] [] [] []).k_⟩ =
         some ⟨some .drainZeroR,(v.1,v.2.1,some (some x)),(PS.mk [] [] [] xs [] [] [] [] [] [] [] [] [] []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u3]
     exact eMo (eST hs (ih (v.1,v.2.1,some (some x)))) (by simp)
 have hdrainZeroY : ∀ (y r : List Bool) (v : PrepVar Dmax),
     EvT sP ⟨some .drainZeroY,v,(PS.mk [] [] y r [] [] [] [] [] [] [] [] [] []).k_⟩
       (some ⟨some .drainZeroR,(v.1,v.2.1,none),(PS.mk [] [] [] r [] [] [] [] [] [] [] [] [] []).k_⟩) (y.length+1):=by
   intro y;induction y with
   | nil =>
     intro r v
     exact eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u2])
   | cons x xs ih =>
     intro r v
     have hs : sP ⟨some .drainZeroY,v,(PS.mk [] [] (x::xs) r [] [] [] [] [] [] [] [] [] []).k_⟩ =
         some ⟨some .drainZeroY,(v.1,v.2.1,some (some x)),(PS.mk [] [] xs r [] [] [] [] [] [] [] [] [] []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u2]
     exact eMo (eST hs (ih r (v.1,v.2.1,some (some x)))) (by simp)
 have hemitCopyEll : ∀ (m k : ℕ) (y r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .emitCopyEll,v,(PS.mk [] (rp m) y r [] [] [] [] (rp k) (rp k) [] [] oR_ []).k_⟩
       (some ⟨some .restEllForPoly,(v.1,v.2.1,none),
         (PS.mk [] [] y r [] [] [] [] (rp (m+k)) (rp (m+k)) [] [] ((delimit (rp m)).reverse++oR_) []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro k y r oR_ v
     have hs : sP ⟨some .emitCopyEll,v,(PS.mk [] [] y r [] [] [] [] (rp k) (rp k) [] [] oR_ []).k_⟩ =
         some ⟨some .restEllForPoly,(v.1,v.2.1,none),(PS.mk [] [] y r [] [] [] [] (rp k) (rp k) [] [] (false::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u1,PS.u12];rfl
     simpa [delimit] using eSt hs
   | succ m ih =>
     intro k y r oR_ v
     have hs : sP ⟨some .emitCopyEll,v,(PS.mk [] (rp (m+1)) y r [] [] [] [] (rp k) (rp k) [] [] oR_ []).k_⟩ =
         some ⟨some .emitCopyEll,(v.1,v.2.1,some (some true)),
           (PS.mk [] (rp m) y r [] [] [] [] (rp (k+1)) (rp (k+1)) [] [] (true::true::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u1,PS.u9,PS.u8,PS.u12,PS.u12];simp [PS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd,dRT]
     exact eMo (eST hs (ih (k+1) y r (true::true::oR_) (v.1,v.2.1,some (some true)))) (by omega)
 have hrestEllForPoly : ∀ (m k : ℕ) (y r : List Bool) (arg : List Bool) (oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .restEllForPoly,v,(PS.mk [] (rp k) y r [] [] [] [] arg (rp m) [] [] oR_ []).k_⟩
       (some ⟨some (.polyAdd 2 j0),(v.1,v.2.1,none),(PS.mk [] (rp (m+k)) y r [] [] [] [] arg [] [] [] oR_ []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro k y r arg oR_ v
     simpa using eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u9])
   | succ m ih =>
     intro k y r arg oR_ v
     have hs : sP ⟨some .restEllForPoly,v,(PS.mk [] (rp k) y r [] [] [] [] arg (rp (m+1)) [] [] oR_ []).k_⟩ =
         some ⟨some .restEllForPoly,(v.1,v.2.1,some (some true)),(PS.mk [] (rp (k+1)) y r [] [] [] [] arg (rp m) [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u9,PS.u1];simp [PS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd];exact eMo (eST hs (ih (k+1) y r arg oR_ (v.1,v.2.1,some (some true)))) (by omega)
 have hemitMoveT : ∀ (m k : ℕ) (ell : ℕ) (y r arg oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .emitMoveT,v,(PS.mk [] (rp ell) y r (rp k) [] [] [] arg [] (rp m) [] oR_ []).k_⟩
       (some ⟨some .emitY,(v.1,v.2.1,none),
         (PS.mk [] (rp ell) y r (rp (m+k)) [] [] [] arg [] [] [] (false::true::((delimit (rp m)).reverse++oR_)) []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro k ell y r arg oR_ v
     have hs : sP ⟨some .emitMoveT,v,(PS.mk [] (rp ell) y r (rp k) [] [] [] arg [] [] [] oR_ []).k_⟩ =
         some ⟨some .emitY,(v.1,v.2.1,none),(PS.mk [] (rp ell) y r (rp k) [] [] [] arg [] [] [] (false::true::false::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u10,PS.u12,PS.u12,PS.u12];rfl
     simpa [delimit] using eSt hs
   | succ m ih =>
     intro k ell y r arg oR_ v
     have hs : sP ⟨some .emitMoveT,v,(PS.mk [] (rp ell) y r (rp k) [] [] [] arg [] (rp (m+1)) [] oR_ []).k_⟩ =
         some ⟨some .emitMoveT,(v.1,v.2.1,some (some true)),
           (PS.mk [] (rp ell) y r (rp (k+1)) [] [] [] arg [] (rp m) [] (true::true::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u10,PS.u4,PS.u12,PS.u12];simp [PS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd,dRT]
     exact eMo (eST hs (ih (k+1) ell y r arg (true::true::oR_) (v.1,v.2.1,some (some true)))) (by omega)
 have hemitY : ∀ (y : List Bool) (ell t : ℕ) (r arg oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .emitY,v,(PS.mk [] (rp ell) y r (rp t) [] [] [] arg [] [] [] oR_ []).k_⟩
       (some ⟨some (.polyAdd 1 j0),(v.1,v.2.1,none),
         (PS.mk [] (rp ell) [] r (rp t) [] [] [] arg [] [] [] ((delimit y).reverse++oR_) []).k_⟩)
       (y.length+1):=by
   intro y;induction y with
   | nil =>
     intro ell t r arg oR_ v
     have hs : sP ⟨some .emitY,v,(PS.mk [] (rp ell) [] r (rp t) [] [] [] arg [] [] [] oR_ []).k_⟩ =
         some ⟨some (.polyAdd 1 j0),(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) [] [] [] arg [] [] [] (false::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u2,PS.u12];rfl
     simpa [delimit] using eSt hs
   | cons b ys ih =>
     intro ell t r arg oR_ v
     have hs : sP ⟨some .emitY,v,(PS.mk [] (rp ell) (b::ys) r (rp t) [] [] [] arg [] [] [] oR_ []).k_⟩ =
         some ⟨some .emitY,(v.1,v.2.1,some (some b)),(PS.mk [] (rp ell) ys r (rp t) [] [] [] arg [] [] [] (b::true::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hC_,tC_,mS_,iS_,cT_,gD_,osI]
       congr 1;rw [PS.u2,PS.u12,PS.u12];rfl
     have hr : (delimit (b::ys)).reverse++oR_=(delimit ys).reverse++(b::true::oR_):=by
       rw [dRC,aA_];rfl
     rw [hr];exact eMo (eST hs (ih ell t r arg (b::true::oR_) (v.1,v.2.1,some (some b)))) (by simp)
 have hemitMoveD : ∀ (m k : ℕ) (ell t : ℕ) (r arg oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .emitMoveD,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp k) [] arg [] (rp m) [] oR_ []).k_⟩
       (some ⟨some (.polyAdd 0 j0),(v.1,v.2.1,none),
         (PS.mk [] (rp ell) [] r (rp t) [] (rp (m+k)) [] arg [] [] [] ((delimit (rp m)).reverse++oR_) []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro k ell t r arg oR_ v
     have hs : sP ⟨some .emitMoveD,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp k) [] arg [] [] [] oR_ []).k_⟩ =
         some ⟨some (.polyAdd 0 j0),(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) [] (rp k) [] arg [] [] [] (false::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u10,PS.u12];rfl
     simpa [delimit] using eSt hs
   | succ m ih =>
     intro k ell t r arg oR_ v
     have hs : sP ⟨some .emitMoveD,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp k) [] arg [] (rp (m+1)) [] oR_ []).k_⟩ =
         some ⟨some .emitMoveD,(v.1,v.2.1,some (some true)),
           (PS.mk [] (rp ell) [] r (rp t) [] (rp (k+1)) [] arg [] (rp m) [] (true::true::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u10,PS.u6,PS.u12,PS.u12];simp [PS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd,dRT]
     exact eMo (eST hs (ih (k+1) ell t r arg (true::true::oR_) (v.1,v.2.1,some (some true)))) (by omega)
 have hmoveL : ∀ (m k : ℕ) (ell t D : ℕ) (r arg oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .moveL,v,(PS.mk [] (rp ell) [] r (rp t) (rp k) (rp D) [] arg [] (rp m) [] oR_ []).k_⟩
       (some ⟨some .drainArgToPairs,(v.1,v.2.1,none),
         (PS.mk [] (rp ell) [] r (rp t) (rp (m+k)) (rp D) [] arg [] [] [] oR_ []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro k ell t D r arg oR_ v
     simpa using eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u10])
   | succ m ih =>
     intro k ell t D r arg oR_ v
     have hs : sP ⟨some .moveL,v,(PS.mk [] (rp ell) [] r (rp t) (rp k) (rp D) [] arg [] (rp (m+1)) [] oR_ []).k_⟩ =
         some ⟨some .moveL,(v.1,v.2.1,some (some true)),(PS.mk [] (rp ell) [] r (rp t) (rp (k+1)) (rp D) [] arg [] (rp m) [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u10,PS.u5];simp [PS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd];exact eMo (eST hs (ih (k+1) ell t D r arg oR_ (v.1,v.2.1,some (some true)))) (by omega)
 have hdrainArgToPairs : ∀ (arg : List Bool) (ell t L D : ℕ) (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .drainArgToPairs,v,(PS.mk [] (rp ell) [] r (rp t) (rp L) (rp D) [] arg [] [] [] oR_ []).k_⟩
       (some ⟨some .pairLoop,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) (rp L) (rp D) [] [] [] [] [] oR_ []).k_⟩)
       (arg.length+1):=by
   intro arg;induction arg with
   | nil =>
     intro ell t L D r oR_ v
     exact eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u8])
   | cons x xs ih =>
     intro ell t L D r oR_ v
     have hs : sP ⟨some .drainArgToPairs,v,(PS.mk [] (rp ell) [] r (rp t) (rp L) (rp D) [] (x::xs) [] [] [] oR_ []).k_⟩ =
         some ⟨some .drainArgToPairs,(v.1,v.2.1,some (some x)),(PS.mk [] (rp ell) [] r (rp t) (rp L) (rp D) [] xs [] [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u8]
     exact eMo (eST hs (ih ell t L D r oR_ (v.1,v.2.1,some (some x)))) (by simp)
 have hemitCopyN : ∀ (m k : ℕ) (ell t rem : ℕ) (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .emitCopyN,v,(PS.mk [] (rp ell) [] r (rp t) (rp m) (rp rem) [] (rp k) (rp k) [] [] oR_ []).k_⟩
       (some ⟨some .restNForCoins,(v.1,v.2.1,none),
         (PS.mk [] (rp ell) [] r (rp t) [] (rp rem) [] (rp (m+k)) (rp (m+k)) [] [] ((delimit (rp m)).reverse++oR_) []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro k ell t rem r oR_ v
     have hs : sP ⟨some .emitCopyN,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp rem) [] (rp k) (rp k) [] [] oR_ []).k_⟩ =
         some ⟨some .restNForCoins,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) [] (rp rem) [] (rp k) (rp k) [] [] (false::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u5,PS.u12];rfl
     simpa [delimit] using eSt hs
   | succ m ih =>
     intro k ell t rem r oR_ v
     have hs : sP ⟨some .emitCopyN,v,(PS.mk [] (rp ell) [] r (rp t) (rp (m+1)) (rp rem) [] (rp k) (rp k) [] [] oR_ []).k_⟩ =
         some ⟨some .emitCopyN,(v.1,v.2.1,some (some true)),
           (PS.mk [] (rp ell) [] r (rp t) (rp m) (rp rem) [] (rp (k+1)) (rp (k+1)) [] [] (true::true::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u5,PS.u9,PS.u8,PS.u12,PS.u12];simp [PS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd,dRT]
     exact eMo (eST hs (ih (k+1) ell t rem r (true::true::oR_) (v.1,v.2.1,some (some true)))) (by omega)
 have hrestNForCoins : ∀ (m k : ℕ) (ell t rem : ℕ) (r arg oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .restNForCoins,v,(PS.mk [] (rp ell) [] r (rp t) (rp k) (rp rem) [] arg (rp m) [] [] oR_ []).k_⟩
       (some ⟨some (.polyAdd 5 j0),(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) (rp (m+k)) (rp rem) [] arg [] [] [] oR_ []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro k ell t rem r arg oR_ v
     simpa using eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u9])
   | succ m ih =>
     intro k ell t rem r arg oR_ v
     have hs : sP ⟨some .restNForCoins,v,(PS.mk [] (rp ell) [] r (rp t) (rp k) (rp rem) [] arg (rp (m+1)) [] [] oR_ []).k_⟩ =
         some ⟨some .restNForCoins,(v.1,v.2.1,some (some true)),(PS.mk [] (rp ell) [] r (rp t) (rp (k+1)) (rp rem) [] arg (rp m) [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u9,PS.u5];simp [PS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd];exact eMo (eST hs (ih (k+1) ell t rem r arg oR_ (v.1,v.2.1,some (some true)))) (by omega)
 have hemitDrainCN : ∀ (m : ℕ) (ell t n rem : ℕ) (r arg oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .emitDrainCN,v,(PS.mk [] (rp ell) [] r (rp t) (rp n) (rp rem) [] arg [] (rp m) [] oR_ []).k_⟩
       (some ⟨some .drainArgIncN,(v.1,v.2.1,none),
         (PS.mk [] (rp ell) [] r (rp t) (rp n) (rp rem) [] arg [] [] [] ((delimit (rp m)).reverse++oR_) []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro ell t n rem r arg oR_ v
     have hs : sP ⟨some .emitDrainCN,v,(PS.mk [] (rp ell) [] r (rp t) (rp n) (rp rem) [] arg [] [] [] oR_ []).k_⟩ =
         some ⟨some .drainArgIncN,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) (rp n) (rp rem) [] arg [] [] [] (false::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u10,PS.u12];rfl
     simpa [delimit] using eSt hs
   | succ m ih =>
     intro ell t n rem r arg oR_ v
     have hs : sP ⟨some .emitDrainCN,v,(PS.mk [] (rp ell) [] r (rp t) (rp n) (rp rem) [] arg [] (rp (m+1)) [] oR_ []).k_⟩ =
         some ⟨some .emitDrainCN,(v.1,v.2.1,some (some true)),
           (PS.mk [] (rp ell) [] r (rp t) (rp n) (rp rem) [] arg [] (rp m) [] (true::true::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u10,PS.u12,PS.u12];rfl
     rw [dRT]
     exact eMo (eST hs (ih ell t n rem r arg (true::true::oR_) (v.1,v.2.1,some (some true)))) (by omega)
 have hdrainArgIncN : ∀ (arg : List Bool) (ell t n rem : ℕ) (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .drainArgIncN,v,(PS.mk [] (rp ell) [] r (rp t) (rp n) (rp rem) [] arg [] [] [] oR_ []).k_⟩
       (some ⟨some .pairLoop,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) (rp (n+1)) (rp rem) [] [] [] [] [] oR_ []).k_⟩)
       (arg.length+1):=by
   intro arg;induction arg with
   | nil =>
     intro ell t n rem r oR_ v
     have hs : sP ⟨some .drainArgIncN,v,(PS.mk [] (rp ell) [] r (rp t) (rp n) (rp rem) [] [] [] [] [] oR_ []).k_⟩ =
         some ⟨some .pairLoop,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) (rp (n+1)) (rp rem) [] [] [] [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u8,PS.u5];simp [PS.k_,rS_]
     simpa using eSt hs
   | cons x xs ih =>
     intro ell t n rem r oR_ v
     have hs : sP ⟨some .drainArgIncN,v,(PS.mk [] (rp ell) [] r (rp t) (rp n) (rp rem) [] (x::xs) [] [] [] oR_ []).k_⟩ =
         some ⟨some .drainArgIncN,(v.1,v.2.1,some (some x)),(PS.mk [] (rp ell) [] r (rp t) (rp n) (rp rem) [] xs [] [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u8]
     exact eMo (eST hs (ih ell t n rem r oR_ (v.1,v.2.1,some (some x)))) (by simp)
 have hpairLoop : ∀ (rem n U : ℕ) (hU : n+rem ≤ U) (ell t : ℕ) (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .pairLoop,v,(PS.mk [] (rp ell) [] r (rp t) (rp n) (rp rem) [] [] [] [] [] oR_ []).k_⟩
       (some ⟨some .drainN,
         (if rem=0 then (v.1,v.2.1,none) else if Dmax=0 then (v.1,v.2.1,none) else (5,⟨Dmax,by omega⟩,none)),
         (PS.mk [] (rp ell) [] r (rp t) (rp (n+rem)) [] [] [] [] [] [] ((encB (pBk_ coins n rem)).reverse++oR_) []).k_⟩)
       (rem * (Dmax * (coins.eval (U+1) * (3 * U+3)+3)+3 * U+coins.eval U+8)+1):=by
   intro rem;induction rem with
   | zero =>
     intro n U _ ell t r oR_ v
     have hs : sP ⟨some .pairLoop,v,(PS.mk [] (rp ell) [] r (rp t) (rp n) [] [] [] [] [] [] oR_ []).k_⟩ =
         some ⟨some .drainN,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) (rp n) [] [] [] [] [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u6]
     simpa [pBk_,encB] using eSt hs
   | succ rem ih =>
     intro n U hU ell t r oR_ v
     have hs : sP ⟨some .pairLoop,v,(PS.mk [] (rp ell) [] r (rp t) (rp n) (rp (rem+1)) [] [] [] [] [] oR_ []).k_⟩ =
         some ⟨some .emitCopyN,(v.1,v.2.1,some (some true)),
           (PS.mk [] (rp ell) [] r (rp t) (rp n) (rp rem) [] [] [] [] [] (false::true::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u6,PS.u12,PS.u12];rfl
     have h1:=hemitCopyN n 0 ell t rem r (false::true::oR_) (v.1,v.2.1,some (some true))
     simp only [rZ_,add_zero] at h1
     let out1:=(delimit (false::rp n)).reverse++oR_
     have hout1 : (delimit (rp n)).reverse++(false::true::oR_)=out1:=by
       dsimp [out1];rw [dRC,aA_];rfl
     rw [hout1] at h1
     have h2:=hrestNForCoins n 0 ell t rem r (rp n) out1 (v.1,v.2.1,none)
     simp only [rZ_,add_zero] at h2
     let st2 : PS:=PS.mk [] (rp ell) [] r (rp t) (rp n) (rp rem) [] (rp n) [] [] [] out1 []
     have h3:=hevalPoly 5 n st2 (v.1,v.2.1,none) rfl rfl rfl rfl
     simp only [afterPoly,pTb_] at h3
     let v3 : PrepVar Dmax:=if Dmax=0 then (v.1,v.2.1,none) else (5,⟨Dmax,by omega⟩,none)
     have h4 : sP ⟨some .startEmitCN,v3,{ st2 with acc:=rp (coins.eval n) }.k_⟩ =
         some ⟨some .emitDrainCN,v3,{ st2 with acc:=rp (coins.eval n),oR_:=false::true::out1 }.k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,osI]
       congr 1;rw [PS.u12,PS.u12];rfl
     have h5:=hemitDrainCN (coins.eval n) ell t n rem r (rp n) (false::true::out1) v3
     let out2:=(delimit (false::rp (coins.eval n))).reverse++out1
     have hout2 : (delimit (rp (coins.eval n))).reverse++(false::true::out1)=out2:=by
       dsimp [out2];rw [dRC,aA_];rfl
     rw [hout2] at h5
     have h6:=hdrainArgIncN (rp n) ell t n rem r out2 (v3.1,v3.2.1,none)
     simp only [lP_] at h6
     have h7:=ih (n+1) U (by omega) ell t r out2 (v3.1,v3.2.1,none)
     have hadd : n+1+rem=n+(rem+1):=by omega
     have hrev_eq : (encB (pBk_ coins (n+1) rem)).reverse++out2 =
         (encB (pBk_ coins n (rem+1))).reverse++oR_:=by
       simp [out2,out1,pBk_,encB]
     have hv_eq : (if rem=0 then (v3.1,v3.2.1,(none : Option (Option Bool)))
         else if Dmax=0 then (v3.1,v3.2.1,none) else (5,⟨Dmax,by omega⟩,none)) =
         (if Dmax=0 then (v.1,v.2.1,none) else (5,⟨Dmax,by omega⟩,none)):=by
       dsimp [v3];split_ifs <;> rfl
     rw [hadd,hrev_eq,hv_eq] at h7
     have hc1 : coins.eval (n+1) ≤ coins.eval (U+1):=poly_eval_mono coins (by omega)
     have hc2 : coins.eval n ≤ coins.eval U:=poly_eval_mono coins (by omega)
     have hmul_le : coins.eval (n+1) * (3 * n+3) ≤ coins.eval (U+1) * (3 * U+3) :=
       Nat.mul_le_mul hc1 (by omega)
     have hD_le : Dmax * (coins.eval (n+1) * (3 * n+3)+3) ≤ Dmax * (coins.eval (U+1) * (3 * U+3)+3) :=
       Nat.mul_le_mul_left _ (by omega)
     have hdist : (rem+1) * (Dmax * (coins.eval (U+1) * (3 * U+3)+3)+3 * U+coins.eval U+8) =
         rem * (Dmax * (coins.eval (U+1) * (3 * U+3)+3)+3 * U+coins.eval U+8) +
         (Dmax * (coins.eval (U+1) * (3 * U+3)+3)+3 * U+coins.eval U+8):=by ring
     exact eCh (eST hs (eAp (eAp (eAp (eAp (eAp h1 h2) h3) (eSt h4)) h5) h6)) h7 (by omega)
 have hdrainN : ∀ (n ell t : ℕ) (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .drainN,v,(PS.mk [] (rp ell) [] r (rp t) (rp n) [] [] [] [] [] [] oR_ []).k_⟩
       (some ⟨some .copyEllForS,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) [] [] [] [] [] [] [] oR_ []).k_⟩)
       (n+1):=by
   intro n;induction n with
   | zero =>
     intro ell t r oR_ v
     exact eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,rZ_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u5])
   | succ n ih =>
     intro ell t r oR_ v
     have hs : sP ⟨some .drainN,v,(PS.mk [] (rp ell) [] r (rp t) (rp (n+1)) [] [] [] [] [] [] oR_ []).k_⟩ =
         some ⟨some .drainN,(v.1,v.2.1,some (some true)),(PS.mk [] (rp ell) [] r (rp t) (rp n) [] [] [] [] [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u5]
     exact eMo (eST hs (ih ell t r oR_ (v.1,v.2.1,some (some true)))) (by omega)
 have hcopyEllForS : ∀ (m k t : ℕ) (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .copyEllForS,v,(PS.mk [] (rp m) [] r (rp t) [] [] [] (rp k) (rp k) [] [] oR_ []).k_⟩
       (some ⟨some .restEllForS,(v.1,v.2.1,none),(PS.mk [] [] [] r (rp t) [] [] [] (rp (m+k)) (rp (m+k)) [] [] oR_ []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro k t r oR_ v
     simpa using eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u1])
   | succ m ih =>
     intro k t r oR_ v
     have hs : sP ⟨some .copyEllForS,v,(PS.mk [] (rp (m+1)) [] r (rp t) [] [] [] (rp k) (rp k) [] [] oR_ []).k_⟩ =
         some ⟨some .copyEllForS,(v.1,v.2.1,some (some true)),(PS.mk [] (rp m) [] r (rp t) [] [] [] (rp (k+1)) (rp (k+1)) [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u1,PS.u9,PS.u8];simp [PS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd];exact eMo (eST hs (ih (k+1) t r oR_ (v.1,v.2.1,some (some true)))) (by omega)
 have hrestEllForS : ∀ (m k t : ℕ) (r arg oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .restEllForS,v,(PS.mk [] (rp k) [] r (rp t) [] [] [] arg (rp m) [] [] oR_ []).k_⟩
       (some ⟨some (.polyAdd 3 j0),(v.1,v.2.1,none),(PS.mk [] (rp (m+k)) [] r (rp t) [] [] [] arg [] [] [] oR_ []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro k t r arg oR_ v
     simpa using eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u9])
   | succ m ih =>
     intro k t r arg oR_ v
     have hs : sP ⟨some .restEllForS,v,(PS.mk [] (rp k) [] r (rp t) [] [] [] arg (rp (m+1)) [] [] oR_ []).k_⟩ =
         some ⟨some .restEllForS,(v.1,v.2.1,some (some true)),(PS.mk [] (rp (k+1)) [] r (rp t) [] [] [] arg (rp m) [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u9,PS.u1];simp [PS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd];exact eMo (eST hs (ih (k+1) t r arg oR_ (v.1,v.2.1,some (some true)))) (by omega)
 have hmoveS : ∀ (m k ell t : ℕ) (r arg oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .moveS,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp k) [] arg [] (rp m) [] oR_ []).k_⟩
       (some ⟨some (.polyAdd 4 j0),(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) [] (rp (m+k)) [] arg [] [] [] oR_ []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro k ell t r arg oR_ v
     simpa using eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u10])
   | succ m ih =>
     intro k ell t r arg oR_ v
     have hs : sP ⟨some .moveS,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp k) [] arg [] (rp (m+1)) [] oR_ []).k_⟩ =
         some ⟨some .moveS,(v.1,v.2.1,some (some true)),(PS.mk [] (rp ell) [] r (rp t) [] (rp (k+1)) [] arg [] (rp m) [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u10,PS.u6];simp [PS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd];exact eMo (eST hs (ih (k+1) ell t r arg oR_ (v.1,v.2.1,some (some true)))) (by omega)
 have hmoveCU : ∀ (m k ell t S : ℕ) (r arg oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .moveCU,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp S) (rp k) arg [] (rp m) [] oR_ []).k_⟩
       (some ⟨some .drainArgToTrials,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) [] (rp S) (rp (m+k)) arg [] [] [] oR_ []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro k ell t S r arg oR_ v
     simpa using eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u10])
   | succ m ih =>
     intro k ell t S r arg oR_ v
     have hs : sP ⟨some .moveCU,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp S) (rp k) arg [] (rp (m+1)) [] oR_ []).k_⟩ =
         some ⟨some .moveCU,(v.1,v.2.1,some (some true)),(PS.mk [] (rp ell) [] r (rp t) [] (rp S) (rp (k+1)) arg [] (rp m) [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u10,PS.u7];simp [PS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd];exact eMo (eST hs (ih (k+1) ell t S r arg oR_ (v.1,v.2.1,some (some true)))) (by omega)
 have hdrainArgToTrials : ∀ (arg : List Bool) (ell t S cu : ℕ) (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .drainArgToTrials,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp S) (rp cu) arg [] [] [] oR_ []).k_⟩
       (some ⟨some .trialLoop,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) [] (rp S) (rp cu) [] [] [] [] oR_ []).k_⟩)
       (arg.length+1):=by
   intro arg;induction arg with
   | nil =>
     intro ell t S cu r oR_ v
     exact eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u8])
   | cons x xs ih =>
     intro ell t S cu r oR_ v
     have hs : sP ⟨some .drainArgToTrials,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp S) (rp cu) (x::xs) [] [] [] oR_ []).k_⟩ =
         some ⟨some .drainArgToTrials,(v.1,v.2.1,some (some x)),(PS.mk [] (rp ell) [] r (rp t) [] (rp S) (rp cu) xs [] [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u8]
     exact eMo (eST hs (ih ell t S cu r oR_ (v.1,v.2.1,some (some x)))) (by simp)
 have hcopyTForBlk : ∀ (m k ell rem cu : ℕ) (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .copyTForBlk,v,(PS.mk [] (rp ell) [] r (rp m) [] (rp rem) (rp cu) (rp k) (rp k) [] [] oR_ []).k_⟩
       (some ⟨some .restTForBlk,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r [] [] (rp rem) (rp cu) (rp (m+k)) (rp (m+k)) [] [] oR_ []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro k ell rem cu r oR_ v
     simpa using eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u4])
   | succ m ih =>
     intro k ell rem cu r oR_ v
     have hs : sP ⟨some .copyTForBlk,v,(PS.mk [] (rp ell) [] r (rp (m+1)) [] (rp rem) (rp cu) (rp k) (rp k) [] [] oR_ []).k_⟩ =
         some ⟨some .copyTForBlk,(v.1,v.2.1,some (some true)),(PS.mk [] (rp ell) [] r (rp m) [] (rp rem) (rp cu) (rp (k+1)) (rp (k+1)) [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u4,PS.u9,PS.u8];simp [PS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd];exact eMo (eST hs (ih (k+1) ell rem cu r oR_ (v.1,v.2.1,some (some true)))) (by omega)
 have hrestTForBlk : ∀ (m k ell rem cu : ℕ) (r arg oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .restTForBlk,v,(PS.mk [] (rp ell) [] r (rp k) [] (rp rem) (rp cu) arg (rp m) [] [] oR_ []).k_⟩
       (some ⟨some .blkLoop,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp (m+k)) [] (rp rem) (rp cu) arg [] [] [] oR_ []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro k ell rem cu r arg oR_ v
     simpa using eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u9])
   | succ m ih =>
     intro k ell rem cu r arg oR_ v
     have hs : sP ⟨some .restTForBlk,v,(PS.mk [] (rp ell) [] r (rp k) [] (rp rem) (rp cu) arg (rp (m+1)) [] [] oR_ []).k_⟩ =
         some ⟨some .restTForBlk,(v.1,v.2.1,some (some true)),(PS.mk [] (rp ell) [] r (rp (k+1)) [] (rp rem) (rp cu) arg (rp m) [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u9,PS.u4];simp [PS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd];exact eMo (eST hs (ih (k+1) ell rem cu r arg oR_ (v.1,v.2.1,some (some true)))) (by omega)
 have hrestEllBlk : ∀ (m k t rem cu : ℕ) (r arg oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .restEllBlk,v,(PS.mk [] (rp k) [] r (rp t) [] (rp rem) (rp cu) arg (rp m) [] [] oR_ []).k_⟩
       (some ⟨some .blkLoop,(v.1,v.2.1,none),(PS.mk [] (rp (m+k)) [] r (rp t) [] (rp rem) (rp cu) arg [] [] [] oR_ []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro k t rem cu r arg oR_ v
     simpa using eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u9])
   | succ m ih =>
     intro k t rem cu r arg oR_ v
     have hs : sP ⟨some .restEllBlk,v,(PS.mk [] (rp k) [] r (rp t) [] (rp rem) (rp cu) arg (rp (m+1)) [] [] oR_ []).k_⟩ =
         some ⟨some .restEllBlk,(v.1,v.2.1,some (some true)),(PS.mk [] (rp (k+1)) [] r (rp t) [] (rp rem) (rp cu) arg (rp m) [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u9,PS.u1];simp [PS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd];exact eMo (eST hs (ih (k+1) t rem cu r arg oR_ (v.1,v.2.1,some (some true)))) (by omega)
 have hemitX : ∀ (m k t rem cu : ℕ) (r arg oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .emitX,v,(PS.mk [] (rp m) [] r (rp t) [] (rp rem) (rp cu) arg (rp k) [] [] oR_ []).k_⟩
       (some ⟨some .blkLoop,(v.1,v.2.1,none),
         (PS.mk [] (rp (m+k)) [] (tPd_ m r).2 (rp t) [] (rp rem) (rp cu) arg [] [] [] ((delimit (tPd_ m r).1).reverse++oR_) []).k_⟩)
       (2 * m+k+2):=by
   intro m;induction m with
   | zero =>
     intro k t rem cu r arg oR_ v
     have hs : sP ⟨some .emitX,v,(PS.mk [] [] [] r (rp t) [] (rp rem) (rp cu) arg (rp k) [] [] oR_ []).k_⟩ =
         some ⟨some .restEllBlk,(v.1,v.2.1,none),(PS.mk [] [] [] r (rp t) [] (rp rem) (rp cu) arg (rp k) [] [] (false::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u1,PS.u12];rfl
     have hr:=hrestEllBlk k 0 t rem cu r arg (false::oR_) (v.1,v.2.1,none)
     simp only [rZ_,add_zero] at hr
     simpa [tPd_,delimit] using eMo (eST hs hr) (by omega)
   | succ m ih =>
     intro k t rem cu r arg oR_ v
     cases r with
     | nil =>
       have hs : sP ⟨some .emitX,v,(PS.mk [] (rp (m+1)) [] [] (rp t) [] (rp rem) (rp cu) arg (rp k) [] [] oR_ []).k_⟩ =
           some ⟨some .emitX,(v.1,v.2.1,none),(PS.mk [] (rp m) [] [] (rp t) [] (rp rem) (rp cu) arg (rp (k+1)) [] [] (false::true::oR_) []).k_⟩ := by
         simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
         rw [PS.u1,PS.u9]
         simp only [PS.k_,hN_,tN_,m0_,Option.getD_none]
         congr 1;rw [PS.u3,PS.u12,PS.u12];simp [PS.k_]
       have hrest:=ih (k+1) t rem cu [] arg (false::true::oR_) (v.1,v.2.1,none)
       have hadd : m+(k+1)=m+1+k:=by omega
       have hdel : (delimit (tPd_ (m+1) []).1).reverse++oR_=(delimit (tPd_ m []).1).reverse++(false::true::oR_):=by
         simp only [tPd_,dRC,aA_];rfl
       have hsnd : (tPd_ (m+1) []).2=(tPd_ m []).2:=rfl
       rw [hadd] at hrest;rw [hdel,hsnd]
       exact eMo (eST hs hrest) (by omega)
     | cons b rs =>
       have hs : sP ⟨some .emitX,v,(PS.mk [] (rp (m+1)) [] (b::rs) (rp t) [] (rp rem) (rp cu) arg (rp k) [] [] oR_ []).k_⟩ =
           some ⟨some .emitX,(v.1,v.2.1,some (some b)),(PS.mk [] (rp m) [] rs (rp t) [] (rp rem) (rp cu) arg (rp (k+1)) [] [] (b::true::oR_) []).k_⟩ := by
         simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
         rw [PS.u1,PS.u9]
         simp only [PS.k_,hC_,tC_,mS_,gD_]
         congr 1;rw [PS.u3,PS.u12,PS.u12];simp [PS.k_]
       have hrest:=ih (k+1) t rem cu rs arg (b::true::oR_) (v.1,v.2.1,some (some b))
       have hadd : m+(k+1)=m+1+k:=by omega
       have hdel : (delimit (tPd_ (m+1) (b::rs)).1).reverse++oR_=(delimit (tPd_ m rs).1).reverse++(b::true::oR_):=by
         simp only [tPd_,dRC,aA_];rfl
       have hsnd : (tPd_ (m+1) (b::rs)).2=(tPd_ m rs).2:=rfl
       rw [hadd] at hrest;rw [hdel,hsnd]
       exact eMo (eST hs hrest) (by omega)
 have hrestCU : ∀ (m k ell t rem : ℕ) (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .restCU,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp rem) (rp k) [] (rp m) [] [] oR_ []).k_⟩
       (some ⟨some .trialLoop,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) [] (rp rem) (rp (m+k)) [] [] [] [] oR_ []).k_⟩)
       (m+1):=by
   intro m;induction m with
   | zero =>
     intro k ell t rem r oR_ v
     simpa using eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u9])
   | succ m ih =>
     intro k ell t rem r oR_ v
     have hs : sP ⟨some .restCU,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp rem) (rp k) [] (rp (m+1)) [] [] oR_ []).k_⟩ =
         some ⟨some .restCU,(v.1,v.2.1,some (some true)),(PS.mk [] (rp ell) [] r (rp t) [] (rp rem) (rp (k+1)) [] (rp m) [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u9,PS.u7];simp [PS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd];exact eMo (eST hs (ih (k+1) ell t rem r oR_ (v.1,v.2.1,some (some true)))) (by omega)
 have hemitRG : ∀ (m k ell t rem : ℕ) (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .emitRG,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp rem) (rp m) [] (rp k) [] [] oR_ []).k_⟩
       (some ⟨some .trialLoop,(v.1,v.2.1,none),
         (PS.mk [] (rp ell) [] (tPd_ m r).2 (rp t) [] (rp rem) (rp (m+k)) [] [] [] [] ((delimit (tPd_ m r).1).reverse++oR_) []).k_⟩)
       (2 * m+k+2):=by
   intro m;induction m with
   | zero =>
     intro k ell t rem r oR_ v
     have hs : sP ⟨some .emitRG,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp rem) [] [] (rp k) [] [] oR_ []).k_⟩ =
         some ⟨some .restCU,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) [] (rp rem) [] [] (rp k) [] [] (false::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u7,PS.u12];rfl
     have hr:=hrestCU k 0 ell t rem r (false::oR_) (v.1,v.2.1,none)
     simp only [rZ_,add_zero] at hr
     simpa [tPd_,delimit] using eMo (eST hs hr) (by omega)
   | succ m ih =>
     intro k ell t rem r oR_ v
     cases r with
     | nil =>
       have hs : sP ⟨some .emitRG,v,(PS.mk [] (rp ell) [] [] (rp t) [] (rp rem) (rp (m+1)) [] (rp k) [] [] oR_ []).k_⟩ =
           some ⟨some .emitRG,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] [] (rp t) [] (rp rem) (rp m) [] (rp (k+1)) [] [] (false::true::oR_) []).k_⟩ := by
         simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
         rw [PS.u7,PS.u9]
         simp only [PS.k_,hN_,tN_,m0_,Option.getD_none]
         congr 1;rw [PS.u3,PS.u12,PS.u12];simp [PS.k_]
       have hrest:=ih (k+1) ell t rem [] (false::true::oR_) (v.1,v.2.1,none)
       have hadd : m+(k+1)=m+1+k:=by omega
       have hdel : (delimit (tPd_ (m+1) []).1).reverse++oR_=(delimit (tPd_ m []).1).reverse++(false::true::oR_):=by
         simp only [tPd_,dRC,aA_];rfl
       have hsnd : (tPd_ (m+1) []).2=(tPd_ m []).2:=rfl
       rw [hadd] at hrest;rw [hdel,hsnd]
       exact eMo (eST hs hrest) (by omega)
     | cons b rs =>
       have hs : sP ⟨some .emitRG,v,(PS.mk [] (rp ell) [] (b::rs) (rp t) [] (rp rem) (rp (m+1)) [] (rp k) [] [] oR_ []).k_⟩ =
           some ⟨some .emitRG,(v.1,v.2.1,some (some b)),(PS.mk [] (rp ell) [] rs (rp t) [] (rp rem) (rp m) [] (rp (k+1)) [] [] (b::true::oR_) []).k_⟩ := by
         simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
         rw [PS.u7,PS.u9]
         simp only [PS.k_,hC_,tC_,mS_,gD_]
         congr 1;rw [PS.u3,PS.u12,PS.u12];simp [PS.k_]
       have hrest:=ih (k+1) ell t rem rs (b::true::oR_) (v.1,v.2.1,some (some b))
       have hadd : m+(k+1)=m+1+k:=by omega
       have hdel : (delimit (tPd_ (m+1) (b::rs)).1).reverse++oR_=(delimit (tPd_ m rs).1).reverse++(b::true::oR_):=by
         simp only [tPd_,dRC,aA_];rfl
       have hsnd : (tPd_ (m+1) (b::rs)).2=(tPd_ m rs).2:=rfl
       rw [hadd] at hrest;rw [hdel,hsnd]
       exact eMo (eST hs hrest) (by omega)
 have hblkLoop : ∀ (bRem ell t rem cu : ℕ) (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .blkLoop,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp rem) (rp cu) (rp bRem) [] [] [] oR_ []).k_⟩
       (some ⟨some .trialLoop,(v.1,v.2.1,none),
         (PS.mk [] (rp ell) [] (tPd_ cu (sBP_ bRem ell r).2).2 (rp t) [] (rp rem) (rp cu) [] [] [] []
           ((encB ((sBP_ bRem ell r).1.map (true :: ·)++[false::(tPd_ cu (sBP_ bRem ell r).2).1])).reverse++oR_) []).k_⟩)
       (bRem * (2 * ell+3)+2 * cu+3):=by
   intro bRem;induction bRem with
   | zero =>
     intro ell t rem cu r oR_ v
     have hs : sP ⟨some .blkLoop,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp rem) (rp cu) [] [] [] [] oR_ []).k_⟩ =
         some ⟨some .emitRG,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) [] (rp rem) (rp cu) [] [] [] [] (false::true::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u8,PS.u12,PS.u12];rfl
     have hrg:=hemitRG cu 0 ell t rem r (false::true::oR_) (v.1,v.2.1,none)
     simp only [add_zero] at hrg
     have hdel : (delimit (tPd_ cu r).1).reverse++(false::true::oR_) =
         (encB ([]++[false::(tPd_ cu r).1])).reverse++oR_:=by
       simp only [nA_,encB,List.map_singleton,List.flatten_singleton,dRC,aA_];rfl
     rw [hdel] at hrg
     simpa [sBP_] using eMo (eST hs hrg) (by omega)
   | succ bRem ih =>
     intro ell t rem cu r oR_ v
     have hs : sP ⟨some .blkLoop,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp rem) (rp cu) (rp (bRem+1)) [] [] [] oR_ []).k_⟩ =
         some ⟨some .emitX,(v.1,v.2.1,some (some true)),(PS.mk [] (rp ell) [] r (rp t) [] (rp rem) (rp cu) (rp bRem) [] [] [] (true::true::oR_) []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u8,PS.u12,PS.u12];rfl
     have hx:=hemitX ell 0 t rem cu r (rp bRem) (true::true::oR_) (v.1,v.2.1,some (some true))
     simp only [add_zero] at hx
     let out1:=(delimit (true::(tPd_ ell r).1)).reverse++oR_
     have hout1 : (delimit (tPd_ ell r).1).reverse++(true::true::oR_)=out1:=by
       dsimp [out1];rw [dRC,aA_];rfl
     rw [hout1] at hx
     have hrest:=ih ell t rem cu (tPd_ ell r).2 out1 (v.1,v.2.1,none)
     have hrev_eq : (encB ((sBP_ bRem ell (tPd_ ell r).2).1.map (true :: ·) ++
           [false::(tPd_ cu (sBP_ bRem ell (tPd_ ell r).2).2).1])).reverse++out1 =
         (encB ((sBP_ (bRem+1) ell r).1.map (true :: ·) ++
           [false::(tPd_ cu (sBP_ (bRem+1) ell r).2).1])).reverse++oR_:=by
       simp [out1,sBP_,encB]
     rw [hrev_eq] at hrest
     exact eCh (eST hs hx) hrest (by ring_nf;omega)
 have htrialLoop : ∀ (S ell t cu : ℕ) (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP
       ⟨some .trialLoop,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp S) (rp cu) [] [] [] [] oR_ []).k_⟩
       (some ⟨some .drainEndEll,(v.1,v.2.1,none),
         (PS.mk [] (rp ell) [] (r.drop (S * (t * ell+cu))) (rp t) [] [] (rp cu) [] [] [] []
           ((encB ((sTr_ S t ell cu r).flatMap fun q=>q.1.map (true :: ·)++[false::q.2])).reverse++oR_) []).k_⟩)
       (S * (2 * t+t * (2 * ell+3)+2 * cu+6)+1):=by
   intro S;induction S with
   | zero =>
     intro ell t cu r oR_ v
     have hs : sP ⟨some .trialLoop,v,(PS.mk [] (rp ell) [] r (rp t) [] [] (rp cu) [] [] [] [] oR_ []).k_⟩ =
         some ⟨some .drainEndEll,(v.1,v.2.1,none),(PS.mk [] (rp ell) [] r (rp t) [] [] (rp cu) [] [] [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI]
       congr 1;rw [PS.u6]
     simpa [sTr_,encB] using eSt hs
   | succ S ih =>
     intro ell t cu r oR_ v
     have hs : sP ⟨some .trialLoop,v,(PS.mk [] (rp ell) [] r (rp t) [] (rp (S+1)) (rp cu) [] [] [] [] oR_ []).k_⟩ =
         some ⟨some .copyTForBlk,(v.1,v.2.1,some (some true)),(PS.mk [] (rp ell) [] r (rp t) [] (rp S) (rp cu) [] [] [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u6]
     have h1:=hcopyTForBlk t 0 ell S cu r oR_ (v.1,v.2.1,some (some true))
     simp only [rZ_,add_zero] at h1
     have h2:=hrestTForBlk t 0 ell S cu r (rp t) oR_ (v.1,v.2.1,none)
     simp only [rZ_,add_zero] at h2
     have h3:=hblkLoop t ell t S cu r oR_ (v.1,v.2.1,none)
     let r1:=(tPd_ cu (sBP_ t ell r).2).2
     have hr1_eq : r1=r.drop (t * ell+cu):=by
       dsimp [r1]
       have hsb : ∀ m (l : List Bool),(sBP_ m ell l).2=l.drop (m * ell):=by
         intro m;induction m with
         | zero=>intro l;simp [sBP_]
         | succ m ihm =>
           intro l;simp only [sBP_,ihm,takePad_snd,List.drop_drop]
           congr 1;ring
       rw [takePad_snd,hsb,List.drop_drop,Nat.add_comm]
     let out1:=(encB ((sBP_ t ell r).1.map (true :: ·)++[false::(tPd_ cu (sBP_ t ell r).2).1])).reverse++oR_
     have h4:=ih ell t cu r1 out1 (v.1,v.2.1,none)
     have hdrop : r1.drop (S * (t * ell+cu))=r.drop ((S+1) * (t * ell+cu)):=by
       rw [hr1_eq,List.drop_drop];congr 1;ring
     have hrev_eq : (encB ((sTr_ S t ell cu r1).flatMap fun q=>q.1.map (true :: ·)++[false::q.2])).reverse++out1 =
         (encB ((sTr_ (S+1) t ell cu r).flatMap fun q=>q.1.map (true :: ·)++[false::q.2])).reverse++oR_:=by
       simp [out1,r1,sTr_,encB]
     rw [hdrop,hrev_eq] at h4
     exact eCh (eST hs (eAp (eAp h1 h2) h3)) h4 (by ring_nf;omega)
 have hrevOut : ∀ (oR_ acc : List Bool) (v : PrepVar Dmax),
     EvT sP ⟨some .revOut,v,(PS.mk [] [] [] [] [] [] [] [] [] [] [] [] oR_ acc).k_⟩
       (some ⟨none,v0,(PS.mk [] [] [] [] [] [] [] [] [] [] [] [] [] (oR_.reverse++acc)).k_⟩)
       (oR_.length+1):=by
   intro oR_;induction oR_ with
   | nil =>
     intro acc v
     simpa using eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u12])
   | cons x xs ih =>
     intro acc v
     have hs : sP ⟨some .revOut,v,(PS.mk [] [] [] [] [] [] [] [] [] [] [] [] (x::xs) acc).k_⟩ =
         some ⟨some .revOut,(v.1,v.2.1,some (some x)),(PS.mk [] [] [] [] [] [] [] [] [] [] [] [] xs (x::acc)).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hC_,tC_,mS_,iS_,cT_,gD_,osI]
       congr 1;rw [PS.u12,PS.u13];rfl
     have hr : (x::xs).reverse++acc=xs.reverse++(x::acc):=by simp
     rw [hr];exact eMo (eST hs (ih (x::acc) (v.1,v.2.1,some (some x)))) (by simp)
 have hdrainEndR : ∀ (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP ⟨some .drainEndR,v,(PS.mk [] [] [] r [] [] [] [] [] [] [] [] oR_ []).k_⟩
       (some ⟨some .revOut,(v.1,v.2.1,none),(PS.mk [] [] [] [] [] [] [] [] [] [] [] [] oR_ []).k_⟩)
       (r.length+1):=by
   intro r;induction r with
   | nil =>
     intro oR_ v
     exact eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u3])
   | cons x xs ih =>
     intro oR_ v
     have hs : sP ⟨some .drainEndR,v,(PS.mk [] [] [] (x::xs) [] [] [] [] [] [] [] [] oR_ []).k_⟩ =
         some ⟨some .drainEndR,(v.1,v.2.1,some (some x)),(PS.mk [] [] [] xs [] [] [] [] [] [] [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u3]
     exact eMo (eST hs (ih oR_ (v.1,v.2.1,some (some x)))) (by simp)
 have hdrainEndCU : ∀ (cu : ℕ) (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP ⟨some .drainEndCU,v,(PS.mk [] [] [] r [] [] [] (rp cu) [] [] [] [] oR_ []).k_⟩
       (some ⟨some .drainEndR,(v.1,v.2.1,none),(PS.mk [] [] [] r [] [] [] [] [] [] [] [] oR_ []).k_⟩)
       (cu+1):=by
   intro cu;induction cu with
   | zero =>
     intro r oR_ v
     exact eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,rZ_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u7])
   | succ cu ih =>
     intro r oR_ v
     have hs : sP ⟨some .drainEndCU,v,(PS.mk [] [] [] r [] [] [] (rp (cu+1)) [] [] [] [] oR_ []).k_⟩ =
         some ⟨some .drainEndCU,(v.1,v.2.1,some (some true)),(PS.mk [] [] [] r [] [] [] (rp cu) [] [] [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u7]
     exact eMo (eST hs (ih r oR_ (v.1,v.2.1,some (some true)))) (by omega)
 have hdrainEndT : ∀ (t cu : ℕ) (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP ⟨some .drainEndT,v,(PS.mk [] [] [] r (rp t) [] [] (rp cu) [] [] [] [] oR_ []).k_⟩
       (some ⟨some .drainEndCU,(v.1,v.2.1,none),(PS.mk [] [] [] r [] [] [] (rp cu) [] [] [] [] oR_ []).k_⟩)
       (t+1):=by
   intro t;induction t with
   | zero =>
     intro cu r oR_ v
     exact eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,rZ_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u4])
   | succ t ih =>
     intro cu r oR_ v
     have hs : sP ⟨some .drainEndT,v,(PS.mk [] [] [] r (rp (t+1)) [] [] (rp cu) [] [] [] [] oR_ []).k_⟩ =
         some ⟨some .drainEndT,(v.1,v.2.1,some (some true)),(PS.mk [] [] [] r (rp t) [] [] (rp cu) [] [] [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u4]
     exact eMo (eST hs (ih cu r oR_ (v.1,v.2.1,some (some true)))) (by omega)
 have hdrainEndEll : ∀ (ell t cu : ℕ) (r oR_ : List Bool) (v : PrepVar Dmax),
     EvT sP ⟨some .drainEndEll,v,(PS.mk [] (rp ell) [] r (rp t) [] [] (rp cu) [] [] [] [] oR_ []).k_⟩
       (some ⟨some .drainEndT,(v.1,v.2.1,none),(PS.mk [] [] [] r (rp t) [] [] (rp cu) [] [] [] [] oR_ []).k_⟩)
       (ell+1):=by
   intro ell;induction ell with
   | zero =>
     intro t cu r oR_ v
     exact eSt (by simp only [sP,TM2.step,pP,stepAux,PS.k_,rZ_,hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [PS.u1])
   | succ ell ih =>
     intro t cu r oR_ v
     have hs : sP ⟨some .drainEndEll,v,(PS.mk [] (rp (ell+1)) [] r (rp t) [] [] (rp cu) [] [] [] [] oR_ []).k_⟩ =
         some ⟨some .drainEndEll,(v.1,v.2.1,some (some true)),(PS.mk [] (rp ell) [] r (rp t) [] [] (rp cu) [] [] [] [] oR_ []).k_⟩ := by
       simp only [sP,TM2.step,pP,stepAux,PS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       congr 1;rw [PS.u1]
     exact eMo (eST hs (ih t cu r oR_ (v.1,v.2.1,some (some true)))) (by omega)
 have hpairLen : ∀ (n rem U : ℕ),n+rem ≤ U →
     (encB (pBk_ coins n rem)).length ≤ rem * (2 * U+2 * coins.eval U+6):=by
   intro n rem;induction rem generalizing n with
   | zero=>intro U _;simp [pBk_,encB]
   | succ rem ih =>
     intro U hU
     simp only [pBk_,encB,mA_,List.flatten_append,mC_,mN_,
       List.flatten_cons,List.flatten_nil,lA_,lDl,lC_,lP_,lN_]
     have hc : coins.eval n ≤ coins.eval U:=poly_eval_mono coins (by omega)
     have hrest:=ih (n+1) U (by omega)
     simp only [encB] at hrest
     have hdist : (rem+1) * (2 * U+2 * coins.eval U+6)=rem * (2 * U+2 * coins.eval U+6)+(2 * U+2 * coins.eval U+6):=by ring
     omega
 have hblkLen : ∀ (m ell : ℕ) (r : List Bool),
     (encB ((sBP_ m ell r).1.map (true :: ·))).length ≤ m * (2 * ell+3):=by
   intro m;induction m with
   | zero=>intro ell r;simp [sBP_,encB]
   | succ m ih =>
     intro ell r
     simp only [sBP_,mC_,encB,List.flatten_cons,lA_,
       lDl,lC_,takePad_length]
     have hrest:=ih ell (tPd_ ell r).2
     simp only [encB] at hrest
     have hdist : (m+1) * (2 * ell+3)=m * (2 * ell+3)+(2 * ell+3):=by ring
     omega
 have htrialLen : ∀ (S t ell cu : ℕ) (r : List Bool),
     (encB ((sTr_ S t ell cu r).flatMap fun q=>q.1.map (true :: ·)++[false::q.2])).length ≤
       S * (t * (2 * ell+3)+2 * cu+3):=by
   intro S;induction S with
   | zero=>intro t ell cu r;simp [sTr_,encB]
   | succ S ih =>
     intro t ell cu r
     simp only [sTr_,List.flatMap_cons,encB,mA_,List.flatten_append,
       List.map_singleton,List.flatten_singleton,lA_,lDl,lC_,takePad_length]
     have h1:=hblkLen t ell r
     simp only [encB] at h1
     have h2:=ih t ell cu (tPd_ cu (sBP_ t ell r).2).2
     simp only [encB] at h2
     have hdist : (S+1) * (t * (2 * ell+3)+2 * cu+3)=S * (t * (2 * ell+3)+2 * cu+3)+(t * (2 * ell+3)+2 * cu+3):=by ring
     omega
 let X:=(Polynomial.X : Polynomial ℕ)
 let C:=(Polynomial.C : ℕ → Polynomial ℕ)
 let X1:=X+C 1
 let pL:=polyL c;let pU:=polyU c;let pD:=polyDiff c;let pT:=polyT c
 let pS:=polyS c k;let pCU:=polyCoinsU c coins
 let pCU1:=coins.comp (pU+C 1)
 let polySum1 : Polynomial ℕ := pL.comp X1+pD.comp X1+pT.comp X1+pS.comp X1+pCU.comp X1
 let Tpoly : Polynomial ℕ :=
   C 10 * X+C 50 +
   C (Dmax+1) * (polySum1 * (C 3 * X+C 3)+C 20) +
   pD * (C Dmax * (pCU1 * (C 3 * pU+C 3)+C 3)+C 5 * pU+C 3 * pCU+C 14) +
   pS * (C 2 * pT+pT * (C 4 * X+C 6)+C 4 * pCU+C 9) +
   C 4 * pT+C 4 * pD+C 4 * pL+C 4 * pU+C 4 * pS+C 4 * pCU
 let prepTM : FinTM2:={
   K:=Fin 14,k₀ := 0,k₁ := 13,Γ := prepΓ,
   Γk₀Fin:=inferInstanceAs (Fintype (Option Bool)),
   Λ := PL_ Dmax,main := .parseEll,σ := PrepVar Dmax,
   initialState:=v0,m:=pP c k coins
 }
 refine ⟨{
   tm:=prepTM
   inputAlphabet:=Equiv.refl (Option Bool)
   outputAlphabet:=Equiv.refl Bool
   time:=Tpoly
   outputsFun:=fun p=>by
     rcases p with ⟨ℓ,y,r⟩
     let N:=(yaoEnc (ℓ,y,r)).length
     have hN : N = ℓ + y.length+r.length+2:=by simp [N,yaoEnc];omega
     let tail1:=y.map some++none::r.map some
     have henc : yaoEnc (ℓ,y,r)=rep ℓ (some true)++none::tail1:=by
       simp [yaoEnc,tail1]
     have hp1:=hparseEll ℓ 0 tail1 v0
     simp only [rZ_,add_zero] at hp1
     have hp2:=hparseY y [] ℓ (r.map some) (0,j0,some none)
     simp only [aN_] at hp2
     have hp3:=hrevY y.reverse [] ℓ (r.map some) (0,j0,some none)
     simp only [rR_,aN_,lR_] at hp3
     have hp4:=hparseR r [] y ℓ (0,j0,none)
     simp only [aN_] at hp4
     have hp5:=hrevR r.reverse [] y ℓ (0,j0,none)
     simp only [rR_,aN_,lR_] at hp5
     have hparse:=eAp (eAp (eAp (eAp hp1 hp2) hp3) hp4) hp5
     have hall : EvT sP
         ⟨some .parseEll,v0,(PS.mk (yaoEnc (ℓ,y,r)) [] [] [] [] [] [] [] [] [] [] [] [] []).k_⟩
         (some ⟨none,v0,(PS.mk [] [] [] [] [] [] [] [] [] [] [] [] [] (iPr_ c k coins (ℓ,y,r))).k_⟩)
         (Tpoly.eval N):=by
       rw [henc]
       cases ℓ with
       | zero =>
         have hchk : sP ⟨some .checkEll,(0,j0,none),(PS.mk [] [] y r [] [] [] [] [] [] [] [] [] []).k_⟩ =
             some ⟨some .drainZeroY,(0,j0,none),(PS.mk [] [] y r [] [] [] [] [] [] [] [] [] []).k_⟩ := by
           simp [sP,TM2.step,pP,stepAux,PS.k_]
         have hd1:=hdrainZeroY y r (0,j0,none)
         have hd2:=hdrainZeroR r (0,j0,none)
         have hT0 : 10 * N+50 ≤ Tpoly.eval N:=by
           simp only [Tpoly,C,X,eval_add,eval_mul,eval_C,eval_X];omega
         simpa [iPr_] using eCh (eAp hparse (eST hchk (eAp hd1 hd2)))
           (eMo (EvalsToInTime.refl _ _) (le_refl 0)) (by omega)
       | succ ℓ' =>
         let ℓ := ℓ' + 1
         let L:=pL.eval ℓ;let U:=pU.eval ℓ;let D:=pD.eval ℓ;let t:=pT.eval ℓ
         let S:=pS.eval ℓ;let cu:=pCU.eval ℓ
         have hLU : L+D=U:=polyL_add_polyDiff c ℓ
         have hchk : sP ⟨some .checkEll,(0,j0,none),(PS.mk [] (rep ℓ true) y r [] [] [] [] [] [] [] [] [] []).k_⟩ =
             some ⟨some .emitCopyEll,(0,j0,some (some true)),(PS.mk [] (rep ℓ true) y r [] [] [] [] [] [] [] [] [false,true] []).k_⟩ := by
           simp only [sP,TM2.step,pP,stepAux,PS.k_,ℓ,rS_,hC_,mS_,iS_,cT_,osI]
           congr 1;rw [PS.u12,PS.u12];rfl
         have he1:=hemitCopyEll ℓ 0 y r [false,true] (0,j0,some (some true))
         simp only [rZ_,add_zero] at he1
         let out1:=(delimit (false::rep ℓ true)).reverse
         have hout1 : (delimit (rep ℓ true)).reverse++[false,true]=out1:=by
           dsimp [out1];rw [dRC]
         rw [hout1] at he1
         have he2:=hrestEllForPoly ℓ 0 y r (rep ℓ true) out1 (0,j0,none)
         simp only [rZ_,add_zero] at he2
         let stT : PS:=PS.mk [] (rep ℓ true) y r [] [] [] [] (rep ℓ true) [] [] [] out1 []
         have ht1:=hevalPoly 2 ℓ stT (0,j0,none) rfl rfl rfl rfl
         simp only [afterPoly,pTb_] at ht1
         let vT : PrepVar Dmax:=if Dmax=0 then (0,j0,none) else (2,⟨Dmax,by omega⟩,none)
         have ht2 : sP ⟨some .startEmitT,vT,{ stT with acc:=rp t }.k_⟩ =
             some ⟨some .emitMoveT,vT,{ stT with acc:=rp t,oR_:=false::true::out1 }.k_⟩ := by
           simp only [sP,TM2.step,pP,stepAux,osI];congr 1;rw [PS.u12,PS.u12];rfl
         have ht3:=hemitMoveT t 0 ℓ y r (rep ℓ true) (false::true::out1) vT
         simp only [rZ_,add_zero] at ht3
         let out2:=(delimit (false::rp t)).reverse++out1
         have hout2 : false::true::((delimit (rp t)).reverse++(false::true::out1))=false::true::out2:=by
           dsimp [out2];rw [dRC];simp
         rw [hout2] at ht3
         have hy1:=hemitY y ℓ t r (rep ℓ true) (false::true::out2) (vT.1,vT.2.1,none)
         let out3:=(delimit (false::y)).reverse++out2
         have hout3 : (delimit y).reverse++(false::true::out2)=out3:=by
           dsimp [out3];rw [dRC,aA_];rfl
         rw [hout3] at hy1
         let stD : PS:=PS.mk [] (rep ℓ true) [] r (rp t) [] [] [] (rep ℓ true) [] [] [] out3 []
         have hd1:=hevalPoly 1 ℓ stD (vT.1,vT.2.1,none) rfl rfl rfl rfl
         simp only [afterPoly,pTb_] at hd1
         let vD : PrepVar Dmax:=if Dmax=0 then (vT.1,vT.2.1,none) else (1,⟨Dmax,by omega⟩,none)
         have hd2 : sP ⟨some .startEmitD,vD,{ stD with acc:=rp D }.k_⟩ =
             some ⟨some .emitMoveD,vD,{ stD with acc:=rp D,oR_:=false::true::out3 }.k_⟩ := by
           simp only [sP,TM2.step,pP,stepAux,osI];congr 1;rw [PS.u12,PS.u12];rfl
         have hd3:=hemitMoveD D 0 ℓ t r (rep ℓ true) (false::true::out3) vD
         simp only [rZ_,add_zero] at hd3
         let out4:=(delimit (false::rp D)).reverse++out3
         have hout4 : (delimit (rp D)).reverse++(false::true::out3)=out4:=by
           dsimp [out4];rw [dRC,aA_];rfl
         rw [hout4] at hd3
         let stL : PS:=PS.mk [] (rep ℓ true) [] r (rp t) [] (rp D) [] (rep ℓ true) [] [] [] out4 []
         have hl1:=hevalPoly 0 ℓ stL (vD.1,vD.2.1,none) rfl rfl rfl rfl
         simp only [afterPoly,pTb_] at hl1
         let vL : PrepVar Dmax:=if Dmax=0 then (vD.1,vD.2.1,none) else (0,⟨Dmax,by omega⟩,none)
         have hl2:=hmoveL L 0 ℓ t D r (rep ℓ true) out4 vL
         simp only [rZ_,add_zero] at hl2
         have hl3:=hdrainArgToPairs (rep ℓ true) ℓ t L D r out4 (vL.1,vL.2.1,none)
         simp only [lP_] at hl3
         have hpl:=hpairLoop D L U (by omega) ℓ t r out4 (vL.1,vL.2.1,none)
         rw [hLU] at hpl
         let out5:=(encB (pBk_ coins L D)).reverse++out4
         let vP : PrepVar Dmax:=if D=0 then (vL.1,vL.2.1,none) else if Dmax=0 then (vL.1,vL.2.1,none) else (5,⟨Dmax,by omega⟩,none)
         have hdn:=hdrainN U ℓ t r out5 vP
         have hce:=hcopyEllForS ℓ 0 t r out5 (vP.1,vP.2.1,none)
         simp only [rZ_,add_zero] at hce
         have hre:=hrestEllForS ℓ 0 t r (rep ℓ true) out5 (vP.1,vP.2.1,none)
         simp only [rZ_,add_zero] at hre
         let stS : PS:=PS.mk [] (rep ℓ true) [] r (rp t) [] [] [] (rep ℓ true) [] [] [] out5 []
         have hs1:=hevalPoly 3 ℓ stS (vP.1,vP.2.1,none) rfl rfl rfl rfl
         simp only [afterPoly,pTb_] at hs1
         let vS : PrepVar Dmax:=if Dmax=0 then (vP.1,vP.2.1,none) else (3,⟨Dmax,by omega⟩,none)
         have hs2:=hmoveS S 0 ℓ t r (rep ℓ true) out5 vS
         simp only [rZ_,add_zero] at hs2
         let stCU : PS:=PS.mk [] (rep ℓ true) [] r (rp t) [] (rp S) [] (rep ℓ true) [] [] [] out5 []
         have hcu1:=hevalPoly 4 ℓ stCU (vS.1,vS.2.1,none) rfl rfl rfl rfl
         simp only [afterPoly,pTb_] at hcu1
         let vCU : PrepVar Dmax:=if Dmax=0 then (vS.1,vS.2.1,none) else (4,⟨Dmax,by omega⟩,none)
         have hcu2:=hmoveCU cu 0 ℓ t S r (rep ℓ true) out5 vCU
         simp only [rZ_,add_zero] at hcu2
         have hcu3:=hdrainArgToTrials (rep ℓ true) ℓ t S cu r out5 (vCU.1,vCU.2.1,none)
         simp only [lP_] at hcu3
         have htl:=htrialLoop S ℓ t cu r out5 (vCU.1,vCU.2.1,none)
         let out6:=(encB ((sTr_ S t ℓ cu r).flatMap fun q=>q.1.map (true :: ·)++[false::q.2])).reverse++out5
         have hout6_eq : out6=(iPr_ c k coins (ℓ,y,r)).reverse:=by
           simp [out6,out5,out4,out3,out2,out1,iPr_,ℓ,L,D,t,S,cu,pL,pD,pT,pS,pCU,encB]
         have he_ell:=hdrainEndEll ℓ t cu (r.drop (S * (t * ℓ + cu))) out6 (vCU.1,vCU.2.1,none)
         have he_t:=hdrainEndT t cu (r.drop (S * (t * ℓ + cu))) out6 (vCU.1,vCU.2.1,none)
         have he_cu:=hdrainEndCU cu (r.drop (S * (t * ℓ + cu))) out6 (vCU.1,vCU.2.1,none)
         have he_r:=hdrainEndR (r.drop (S * (t * ℓ + cu))) out6 (vCU.1,vCU.2.1,none)
         have hro:=hrevOut out6 [] (vCU.1,vCU.2.1,none)
         rw [hout6_eq,rR_,aN_,lR_] at hro
         have hℓ_le : ℓ ≤ N:=by omega
         have hdrop_le : (r.drop (S * (t * ℓ + cu))).length ≤ r.length:=by simp
         have hout_len : (iPr_ c k coins (ℓ,y,r)).length ≤
             2 * ℓ + 2 * t+2 * y.length+2 * D+12 +
             D * (2 * U+2 * cu+6)+S * (t * (2 * ℓ + 3)+2 * cu+3):=by
           have h1:=hpairLen L D U (by omega)
           have h2:=htrialLen S t ℓ cu r
           have hcu_eq : coins.eval U=cu:=by simp [cu,pCU,polyCoinsU,U,pU,Polynomial.eval_comp]
           rw [hcu_eq] at h1
           have : (iPr_ c k coins (ℓ,y,r)).length =
               (2 * (ℓ + 1)+1)+(2 * (t+1)+1)+(2 * (y.length+1)+1)+(2 * (D+1)+1) +
               (encB (pBk_ coins L D)).length +
               (encB ((sTr_ S t ℓ cu r).flatMap fun q=>q.1.map (true :: ·)++[false::q.2])).length:=by
             simp [iPr_,ℓ,L,D,t,S,cu,pL,pD,pT,pS,pCU,encB];omega
           omega
         have hmL : L ≤ pL.eval N:=poly_eval_mono pL hℓ_le
         have hmU : U ≤ pU.eval N:=poly_eval_mono pU hℓ_le
         have hmD : D ≤ pD.eval N:=poly_eval_mono pD hℓ_le
         have hmT : t ≤ pT.eval N:=poly_eval_mono pT hℓ_le
         have hmS : S ≤ pS.eval N:=poly_eval_mono pS hℓ_le
         have hmCU : cu ≤ pCU.eval N:=poly_eval_mono pCU hℓ_le
         have hmCU1 : coins.eval (U+1) ≤ pCU1.eval N:=by
           have : pCU1.eval N=coins.eval (pU.eval N+1):=by simp [pCU1,C,Polynomial.eval_comp]
           rw [this];exact poly_eval_mono coins (by omega)
         have hcu_eq : coins.eval U=cu:=by simp [cu,pCU,polyCoinsU,U,pU,Polynomial.eval_comp]
         have hpoly5 : pL.eval (ℓ + 1)+pD.eval (ℓ + 1)+pT.eval (ℓ + 1)+pS.eval (ℓ + 1)+pCU.eval (ℓ + 1) ≤ polySum1.eval N:=by
           have h1:=poly_eval_mono (pL.comp X1) hℓ_le
           have h2:=poly_eval_mono (pD.comp X1) hℓ_le
           have h3:=poly_eval_mono (pT.comp X1) hℓ_le
           have h4:=poly_eval_mono (pS.comp X1) hℓ_le
           have h5:=poly_eval_mono (pCU.comp X1) hℓ_le
           simp only [polySum1,X1,X,C,eval_add,Polynomial.eval_comp,eval_X,eval_C] at h1 h2 h3 h4 h5 ⊢
           omega
         have hhorner_sum :
             Dmax * (pT.eval (ℓ + 1) * (3 * ℓ + 3)+3) +
             Dmax * (pD.eval (ℓ + 1) * (3 * ℓ + 3)+3) +
             Dmax * (pL.eval (ℓ + 1) * (3 * ℓ + 3)+3) +
             Dmax * (pS.eval (ℓ + 1) * (3 * ℓ + 3)+3) +
             Dmax * (pCU.eval (ℓ + 1) * (3 * ℓ + 3)+3) ≤
             (Dmax+1) * (polySum1.eval N * (3 * N+3)+20):=by
           have h1 : (pT.eval (ℓ + 1)+pD.eval (ℓ + 1)+pL.eval (ℓ + 1)+pS.eval (ℓ + 1)+pCU.eval (ℓ + 1)) * (3 * ℓ + 3) ≤
               polySum1.eval N * (3 * N+3):=Nat.mul_le_mul (by omega) (by omega)
           have h2 : Dmax * (pT.eval (ℓ + 1) * (3 * ℓ + 3)+3) +
               Dmax * (pD.eval (ℓ + 1) * (3 * ℓ + 3)+3) +
               Dmax * (pL.eval (ℓ + 1) * (3 * ℓ + 3)+3) +
               Dmax * (pS.eval (ℓ + 1) * (3 * ℓ + 3)+3) +
               Dmax * (pCU.eval (ℓ + 1) * (3 * ℓ + 3)+3) =
               Dmax * ((pT.eval (ℓ + 1)+pD.eval (ℓ + 1)+pL.eval (ℓ + 1)+pS.eval (ℓ + 1)+pCU.eval (ℓ + 1)) * (3 * ℓ + 3)+15):=by ring
           rw [h2];exact Nat.mul_le_mul (Nat.le_succ Dmax) (by omega)
         have hpair_tot :
             D * (Dmax * (coins.eval (U+1) * (3 * U+3)+3)+3 * U+coins.eval U+8) +
             D * (2 * U+2 * cu+6) ≤
             pD.eval N * (Dmax * (pCU1.eval N * (3 * pU.eval N+3)+3)+5 * pU.eval N+3 * pCU.eval N+14):=by
           rw [hcu_eq]
           have h1 : D * (Dmax * (coins.eval (U+1) * (3 * U+3)+3)+3 * U+cu+8)+D * (2 * U+2 * cu+6) =
               D * (Dmax * (coins.eval (U+1) * (3 * U+3)+3)+5 * U+3 * cu+14):=by ring
           rw [h1]
           have h2 : coins.eval (U+1) * (3 * U+3) ≤ pCU1.eval N * (3 * pU.eval N+3) :=
             Nat.mul_le_mul hmCU1 (by omega)
           have h3 : Dmax * (coins.eval (U+1) * (3 * U+3)+3) ≤ Dmax * (pCU1.eval N * (3 * pU.eval N+3)+3) :=
             Nat.mul_le_mul_left _ (by omega)
           exact Nat.mul_le_mul hmD (by omega)
         have htrial_tot :
             S * (2 * t+t * (2 * ℓ + 3)+2 * cu+6)+S * (t * (2 * ℓ + 3)+2 * cu+3) ≤
             pS.eval N * (2 * pT.eval N+pT.eval N * (4 * N+6)+4 * pCU.eval N+9):=by
           have h1 : S * (2 * t+t * (2 * ℓ + 3)+2 * cu+6)+S * (t * (2 * ℓ + 3)+2 * cu+3) =
               S * (2 * t+t * (4 * ℓ + 6)+4 * cu+9):=by ring
           rw [h1]
           have h2 : t * (4 * ℓ + 6) ≤ pT.eval N * (4 * N+6):=Nat.mul_le_mul hmT (by omega)
           exact Nat.mul_le_mul hmS (by omega)
         have hT : Tpoly.eval N =
             10 * N+50+(Dmax+1) * (polySum1.eval N * (3 * N+3)+20) +
             pD.eval N * (Dmax * (pCU1.eval N * (3 * pU.eval N+3)+3)+5 * pU.eval N+3 * pCU.eval N+14) +
             pS.eval N * (2 * pT.eval N+pT.eval N * (4 * N+6)+4 * pCU.eval N+9) +
             4 * pT.eval N+4 * pD.eval N+4 * pL.eval N+4 * pU.eval N+4 * pS.eval N+4 * pCU.eval N:=by
           simp only [Tpoly,C,X,eval_add,eval_mul,eval_C,eval_X]
         have hchain1:=eAp (eAp (eAp hparse (eSt hchk)) he1) he2
         have hchain2:=eAp (eAp (eAp (eAp hchain1 ht1) (eSt ht2)) ht3) hy1
         have hchain3:=eAp (eAp (eAp (eAp (eAp (eAp hchain2 hd1) (eSt hd2)) hd3) hl1) hl2) hl3
         have hchain4:=eAp (eAp (eAp (eAp hchain3 hpl) hdn) hce) hre
         have hchain5:=eAp (eAp (eAp (eAp (eAp hchain4 hs1) hs2) hcu1) hcu2) hcu3
         have hchain6:=eAp (eAp (eAp (eAp (eAp hchain5 htl) he_ell) he_t) he_cu) he_r
         rw [hout6_eq] at hchain6
         dsimp only [pT,pD,pL,pS,pCU] at hhorner_sum
         exact eCh (m:=Tpoly.eval N) hchain6 hro (by omega)
     refine ⟨⟨hall.steps,?_⟩,hall.steps_le_m⟩
     have hinit : initList prepTM (List.map (Equiv.refl (Option Bool)).invFun (yaoEnc (ℓ,y,r))) =
         ⟨some .parseEll,v0,(PS.mk (yaoEnc (ℓ,y,r)) [] [] [] [] [] [] [] [] [] [] [] [] []).k_⟩ := by
       unfold initList prepTM;congr 1;funext x;fin_cases x <;> simp [PS.k_]
     have hhalt : Option.map (haltList prepTM) (some (List.map (Equiv.refl Bool).invFun (iPr_ c k coins (ℓ,y,r)))) =
         some ⟨none,v0,(PS.mk [] [] [] [] [] [] [] [] [] [] [] [] [] (iPr_ c k coins (ℓ,y,r))).k_⟩ := by
       simp only [mS_];congr 1;unfold haltList prepTM;congr 1;funext x;fin_cases x <;> simp [PS.k_]
     exact Eq.trans (congrArg (fun c' => (flip bind sP)^[hall.steps] (some c')) hinit)
       (Eq.trans hall.evals_in_steps hhalt.symm)
 }⟩
def tagMapAux (f : List Bool → List Bool) : ℕ → List Bool → List Bool
 | 0,_=>[]
 | fuel+1,s =>
  match scB [] s with
  | none=>[]
  | some ([],rest)=>delimit []++tagMapAux f fuel rest
  | some (true::x,rest)=>delimit (f x)++tagMapAux f fuel rest
  | some (false::x,rest)=>delimit x++tagMapAux f fuel rest
lemma tagMapAux_eq_of_ge (f : List Bool → List Bool) :
  ∀ (s : List Bool) (f₁ f₂ : ℕ),s.length ≤ f₁ → s.length ≤ f₂ →
   tagMapAux f f₁ s=tagMapAux f f₂ s:=by
 intro s
 induction hn : s.length using Nat.strongRecOn generalizing s with
 | ind n ih =>
  intro f₁ f₂ h1 h2;subst hn
  cases hsc : scB [] s with
  | none=>cases f₁ <;> cases f₂ <;> simp [tagMapAux,hsc]
  | some p =>
   rcases p with ⟨blk,rest⟩
   have ⟨hlen,_⟩ := scBL hsc
   simp only [lN_,nZ_] at hlen
   cases f₁ with
   | zero=>omega
   | succ f₁' =>
    cases f₂ with
    | zero=>omega
    | succ f₂' =>
     simp only [tagMapAux,hsc]
     cases blk with
     | nil=>dsimp only;congr 1;exact ih rest.length (by omega) rest rfl f₁' f₂' (by omega) (by omega)
     | cons tg x =>
      cases tg <;> dsimp only <;> congr 1 <;>
       exact ih rest.length (by omega) rest rfl f₁' f₂' (by omega) (by omega)
def tMp_ (f : List Bool → List Bool) (s : List Bool) : List Bool :=
 tagMapAux f s.length s
lemma tagMap_encodeBlocks_step (f : List Bool → List Bool) (b : List Bool) (rest : List (List Bool)) :
  tMp_ f (encB (b::rest)) =
   (match b with | []=>delimit [] | true::x=>delimit (f x) | false::x=>delimit x) ++
    tMp_ f (encB rest):=by
 unfold tMp_
 have hsc : scB [] (encB (b::rest))=some (b,encB rest):=by
  simpa [encB] using scBD [] b (encB rest)
 have hlen : (encB (b::rest)).length=2 * b.length+1+(encB rest).length:=by
  simp [encB]
 obtain ⟨m,hm⟩ : ∃ m,(encB (b::rest)).length=m+1 :=
  ⟨2 * b.length+(encB rest).length,by omega⟩
 rw [hm,tagMapAux,hsc]
 have heq:=tagMapAux_eq_of_ge f (encB rest) m (encB rest).length (by omega) le_rfl
 cases b with
 | nil=>simp [heq]
 | cons tg x=>cases tg <;> simp [heq]
lemma tagMap_encodeBlocks_false (f : List Bool → List Bool) (xs : List (List Bool)) (rest : List (List Bool)) :
   tMp_ f (encB (xs.map (false :: ·)++rest)) =
     encB xs++tMp_ f (encB rest):=by
 induction xs with
 | nil=>simp [encB]
 | cons x xs ih =>
   rw [mC_,cA_,tagMap_encodeBlocks_step,ih]
   simp [encB]
lemma tagMap_encodeBlocks_true (f : List Bool → List Bool) (xs : List (List Bool)) (rest : List (List Bool)) :
   tMp_ f (encB (xs.map (true :: ·)++rest)) =
     encB (xs.map f)++tMp_ f (encB rest):=by
 induction xs with
 | nil=>simp [encB]
 | cons x xs ih =>
   rw [mC_,cA_,tagMap_encodeBlocks_step,ih]
   simp [encB]
inductive TL_
 | readTag | revCur | dispatch | toCurRev | revToF | encF | encRaw | drainCur | revOut
deriving DecidableEq
def tagLabelEquiv : TL_ ≃ Fin 9 where
 toFun
  | .readTag=>0 | .revCur=>1 | .dispatch=>2 | .toCurRev=>3
  | .revToF=>4 | .encF=>5 | .encRaw=>6 | .drainCur=>7 | .revOut=>8
 invFun x:=match x.val with
  | 0 => .readTag | 1 => .revCur | 2 => .dispatch | 3 => .toCurRev
  | 4 => .revToF | 5 => .encF | 6 => .encRaw | 7 => .drainCur | _ => .revOut
 left_inv x:=by cases x <;> rfl
 right_inv x:=by fin_cases x <;> rfl
instance : Fintype TL_:=Fintype.ofEquiv (Fin 9) tagLabelEquiv.symm
structure TS where
 inp : List Bool
 cR_ : List Bool
 cur : List Bool
 oR_ : List Bool
 out : List Bool
def TS.k_ (st : TS) : Fin 5 → List Bool
 | ⟨0,_⟩ => st.inp | ⟨1,_⟩ => st.cR_ | ⟨2,_⟩ => st.cur | ⟨3,_⟩ => st.oR_ | ⟨4,_⟩ => st.out
lemma TS.u0 (st : TS) (v : List Bool) : update st.k_ 0 v={ st with inp:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma TS.u1 (st : TS) (v : List Bool) : update st.k_ 1 v={ st with cR_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma TS.u2 (st : TS) (v : List Bool) : update st.k_ 2 v={ st with cur:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma TS.u3 (st : TS) (v : List Bool) : update st.k_ 3 v={ st with oR_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma TS.u4 (st : TS) (v : List Bool) : update st.k_ 4 v={ st with out:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma tm2_tagMap {f : List Bool → List Bool}
  (hf : TM2ComputableInPolyTime id id f) :
  Nonempty (TM2ComputableInPolyTime id id (tMp_ f)):=by
 let qI0:=hf.tm.initialState
 let _ : DecidableEq hf.tm.K:=hf.tm.kDecidableEq
 let _ : Fintype hf.tm.K:=hf.tm.kFin
 let _ : Fintype hf.tm.Λ := hf.tm.ΛFin
 let _ : Fintype hf.tm.σ := hf.tm.σFin
 let _ : Fintype (hf.tm.Γ hf.tm.k₀):=hf.tm.Γk₀Fin
 let prog : TL_ ⊕ hf.tm.Λ →
   TM2.Stmt (sumΓ (fun _ : Fin 5=>Bool) hf.tm.Γ) (TL_ ⊕ hf.tm.Λ) (Option Bool × hf.tm.σ)
  | inl .readTag =>
   pop (inl 0) (fun s o=>(o,s.2)) <|
    branch (fun s=>s.1 == some true)
     (pop (inl 0) (fun s o=>(o,s.2)) <|
      branch (fun s=>s.1.isSome)
       (push (inl 1) (fun s=>s.1.getD false)<|goto (fun _=>inl .readTag))
       (goto (fun _=>inl .drainCur)))
     (branch (fun s=>s.1 == some false)
      (goto (fun _=>inl .revCur))
      (goto (fun _=>inl .drainCur)))
  | inl .revCur =>
   pop (inl 1) (fun s o=>(o,s.2)) <|
    branch (fun s=>s.1.isSome)
     (push (inl 2) (fun s=>s.1.getD false)<|goto (fun _=>inl .revCur))
     (goto (fun _=>inl .dispatch))
  | inl .dispatch =>
   pop (inl 2) (fun s o=>(o,s.2)) <|
    branch (fun s=>s.1 == some true)
     (goto (fun _=>inl .toCurRev))
     (branch (fun s=>s.1 == some false)
      (goto (fun _=>inl .encRaw))
      (push (inl 3) (fun _=>false)<|goto (fun _=>inl .readTag)))
  | inl .toCurRev =>
   pop (inl 2) (fun s o=>(o,s.2)) <|
    branch (fun s=>s.1.isSome)
     (push (inl 1) (fun s=>s.1.getD false)<|goto (fun _=>inl .toCurRev))
     (goto (fun _=>inl .revToF))
  | inl .revToF =>
   pop (inl 1) (fun s o=>(o,s.2)) <|
    branch (fun s=>s.1.isSome)
     (push (inr hf.tm.k₀) (fun s=>hf.inputAlphabet.invFun (s.1.getD false)) <|
      goto (fun _=>inl .revToF))
     (goto (fun _=>inr hf.tm.main))
  | inl .encF =>
   pop (inr hf.tm.k₁) (fun s o=>(o.map hf.outputAlphabet,s.2)) <|
    branch (fun s=>s.1.isSome)
     (push (inl 3) (fun _=>true)<|push (inl 3) (fun s=>s.1.getD false) <|
      goto (fun _=>inl .encF))
     (push (inl 3) (fun _=>false)<|goto (fun _=>inl .readTag))
  | inl .encRaw =>
   pop (inl 2) (fun s o=>(o,s.2)) <|
    branch (fun s=>s.1.isSome)
     (push (inl 3) (fun _=>true)<|push (inl 3) (fun s=>s.1.getD false) <|
      goto (fun _=>inl .encRaw))
     (push (inl 3) (fun _=>false)<|goto (fun _=>inl .readTag))
  | inl .drainCur =>
   pop (inl 1) (fun s o=>(o,s.2)) <|
    branch (fun s=>s.1.isSome) (goto (fun _=>inl .drainCur)) (goto (fun _=>inl .revOut))
  | inl .revOut =>
   pop (inl 3) (fun s o=>(o,s.2)) <|
    branch (fun s=>s.1.isSome)
     (push (inl 4) (fun s=>s.1.getD false)<|goto (fun _=>inl .revOut))
     (load (fun s=>(none,s.2)) halt)
  | inr l=>lSt inr (inl .encF) (hf.tm.m l)
 let Tpoly : Polynomial ℕ :=
  Polynomial.X * (hf.time+Polynomial.C 3 * oBP hf+Polynomial.C 3 * Polynomial.X+Polynomial.C 8)+Polynomial.C 3
 refine ⟨{
  tm:={
   K:=Fin 5 ⊕ hf.tm.K
   k₀ := inl 0
   k₁ := inl 4
   Γ := sumΓ (fun _ : Fin 5=>Bool) hf.tm.Γ
   Λ := TL_ ⊕ hf.tm.Λ
   main:=inl .readTag
   σ := Option Bool × hf.tm.σ
   initialState:=(none,qI0)
   m:=prog
  }
  inputAlphabet:=Equiv.refl Bool
  outputAlphabet:=Equiv.refl Bool
  time:=Tpoly
  outputsFun:=fun s0=>by
   let stepM:=TM2.step prog
   let nSb : ∀ k : hf.tm.K,List (hf.tm.Γ k):=fun _=>[]
   have hdrain : ∀ (inp cR_ oR_ out : List Bool) (b : Option Bool),
     EvT stepM
      ⟨some (inl .drainCur),(b,qI0),
       cS (TS.mk inp cR_ [] oR_ out).k_ nSb⟩
      (some ⟨some (inl .revOut),(none,qI0),
       cS (TS.mk inp [] [] oR_ out).k_ nSb⟩)
      (cR_.length+1):=by
    intro inp cR_;induction cR_ with
    | nil =>
     intro oR_ out b
     simpa using eSt (by simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,
      hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,TS.u1])
    | cons x xs ih =>
     intro oR_ out b
     have hs : stepM ⟨some (inl .drainCur),(b,qI0),
       cS (TS.mk inp (x::xs) [] oR_ out).k_ nSb⟩ =
       some ⟨some (inl .drainCur),(some x,qI0),
        cS (TS.mk inp xs [] oR_ out).k_ nSb⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,hC_,
       tC_,iS_,cT_,osI]
      congr 1;rw [uCI,TS.u1]
     exact eMo (eST hs (ih oR_ out (some x))) (by simp)
   have hrevOut : ∀ (oR_ acc : List Bool) (b : Option Bool),
     EvT stepM
      ⟨some (inl .revOut),(b,qI0),
       cS (TS.mk [] [] [] oR_ acc).k_ nSb⟩
      (some ⟨none,(none,qI0),
       cS (TS.mk [] [] [] [] (oR_.reverse++acc)).k_ nSb⟩)
      (oR_.length+1):=by
    intro oR_;induction oR_ with
    | nil =>
     intro acc b
     simpa using eSt (by simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,
      hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,TS.u3])
    | cons x xs ih =>
     intro acc b
     have hs : stepM ⟨some (inl .revOut),(b,qI0),
       cS (TS.mk [] [] [] (x::xs) acc).k_ nSb⟩ =
       some ⟨some (inl .revOut),(some x,qI0),
        cS (TS.mk [] [] [] xs (x::acc)).k_ nSb⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,hC_,
       tC_,iS_,cT_,gD_,osI]
      congr 1;rw [uCI,TS.u3,uCI,TS.u4];rfl
     have hr : (x::xs).reverse++acc=xs.reverse++(x::acc):=by simp
     rw [hr];exact eMo (eST hs (ih (x::acc) (some x))) (by simp)
   have hrevCur : ∀ (inp cR_ cur oR_ : List Bool) (b : Option Bool),
     EvT stepM
      ⟨some (inl .revCur),(b,qI0),
       cS (TS.mk inp cR_ cur oR_ []).k_ nSb⟩
      (some ⟨some (inl .dispatch),(none,qI0),
       cS (TS.mk inp [] (cR_.reverse++cur) oR_ []).k_ nSb⟩)
      (cR_.length+1):=by
    intro inp cR_;induction cR_ with
    | nil =>
     intro cur oR_ b
     simpa using eSt (by simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,
      hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,TS.u1])
    | cons x xs ih =>
     intro cur oR_ b
     have hs : stepM ⟨some (inl .revCur),(b,qI0),
       cS (TS.mk inp (x::xs) cur oR_ []).k_ nSb⟩ =
       some ⟨some (inl .revCur),(some x,qI0),
        cS (TS.mk inp xs (x::cur) oR_ []).k_ nSb⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,hC_,
       tC_,iS_,cT_,gD_,osI]
      congr 1;rw [uCI,TS.u1,uCI,TS.u2];rfl
     have hr : (x::xs).reverse++cur=xs.reverse++(x::cur):=by simp
     rw [hr];exact eMo (eST hs (ih (x::cur) oR_ (some x))) (by simp)
   have htoCurRev : ∀ (inp cur cR_ oR_ : List Bool) (b : Option Bool),
     EvT stepM
      ⟨some (inl .toCurRev),(b,qI0),
       cS (TS.mk inp cR_ cur oR_ []).k_ nSb⟩
      (some ⟨some (inl .revToF),(none,qI0),
       cS (TS.mk inp (cur.reverse++cR_) [] oR_ []).k_ nSb⟩)
      (cur.length+1):=by
    intro inp cur;induction cur with
    | nil =>
     intro cR_ oR_ b
     simpa using eSt (by simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,
      hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,TS.u2])
    | cons x xs ih =>
     intro cR_ oR_ b
     have hs : stepM ⟨some (inl .toCurRev),(b,qI0),
       cS (TS.mk inp cR_ (x::xs) oR_ []).k_ nSb⟩ =
       some ⟨some (inl .toCurRev),(some x,qI0),
        cS (TS.mk inp (x::cR_) xs oR_ []).k_ nSb⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,hC_,
       tC_,iS_,cT_,gD_,osI]
      congr 1;rw [uCI,TS.u2,uCI,TS.u1];rfl
     have hr : (x::xs).reverse++cR_=xs.reverse++(x::cR_):=by simp
     rw [hr];exact eMo (eST hs (ih (x::cR_) oR_ (some x))) (by simp)
   have hrevToF : ∀ (inp cR_ oR_ acc : List Bool) (b : Option Bool),
     EvT stepM
      ⟨some (inl .revToF),(b,qI0),
       cS (TS.mk inp cR_ [] oR_ []).k_
        (sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun acc))⟩
      (some ⟨some (inr hf.tm.main),(none,qI0),
       cS (TS.mk inp [] [] oR_ []).k_
        (sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun (cR_.reverse++acc)))⟩)
      (cR_.length+1):=by
    intro inp cR_;induction cR_ with
    | nil =>
     intro oR_ acc b
     simpa using eSt (by simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,
      hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,TS.u1])
    | cons x xs ih =>
     intro oR_ acc b
     have hs : stepM ⟨some (inl .revToF),(b,qI0),
       cS (TS.mk inp (x::xs) [] oR_ []).k_
        (sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun acc))⟩ =
       some ⟨some (inl .revToF),(some x,qI0),
        cS (TS.mk inp xs [] oR_ []).k_
         (sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun (x::acc)))⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,hC_,
       tC_,iS_,cT_,gD_,osI]
      congr 1;rw [uCI,TS.u1,uCR]
      simp only [mC_,cS,singleStk_self,update_singleStk_self]
     have hr : (x::xs).reverse++acc=xs.reverse++(x::acc):=by simp
     rw [hr];exact eMo (eST hs (ih oR_ (x::acc) (some x))) (by simp)
   have hencF : ∀ (inp y oR_ : List Bool) (b : Option Bool),
     EvT stepM
      ⟨some (inl .encF),(b,qI0),
       cS (TS.mk inp [] [] oR_ []).k_
        (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun y))⟩
      (some ⟨some (inl .readTag),(none,qI0),
       cS (TS.mk inp [] [] ((delimit y).reverse++oR_) []).k_ nSb⟩)
      (y.length+1):=by
    intro inp y;induction y with
    | nil =>
     intro oR_ b
     have hs : stepM ⟨some (inl .encF),(b,qI0),
       cS (TS.mk inp [] [] oR_ []).k_ (sSk hf.tm.k₁ [])⟩ =
       some ⟨some (inl .readTag),(none,qI0),
        cS (TS.mk inp [] [] (false::oR_) []).k_ nSb⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,singleStk_self,hN_,
       tN_,m0_,iN_,cF_,osI]
      congr 1;rw [uCR,update_singleStk_self,singleStk_nil,
       uCI,TS.u3];rfl
     simpa [delimit] using eSt hs
    | cons x xs ih =>
     intro oR_ b
     have hinv : hf.outputAlphabet (hf.outputAlphabet.invFun x)=x:=hf.outputAlphabet.right_inv x
     have hs : stepM ⟨some (inl .encF),(b,qI0),
       cS (TS.mk inp [] [] oR_ []).k_
        (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun (x::xs)))⟩ =
       some ⟨some (inl .encF),(some x,qI0),
        cS (TS.mk inp [] [] (x::true::oR_) []).k_
         (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun xs))⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,singleStk_self,mC_,
       hC_,tC_,mS_,hinv,iS_,cT_,
       gD_,osI]
      congr 1;rw [uCR,update_singleStk_self,uCI,
       TS.u3,uCI,TS.u3];rfl
     have hr : (delimit (x::xs)).reverse++oR_=(delimit xs).reverse++(x::true::oR_):=by
      rw [dRC,aA_];rfl
     rw [hr];exact eMo (eST hs (ih (x::true::oR_) (some x))) (by simp)
   have hencRaw : ∀ (inp y oR_ : List Bool) (b : Option Bool),
     EvT stepM
      ⟨some (inl .encRaw),(b,qI0),
       cS (TS.mk inp [] y oR_ []).k_ nSb⟩
      (some ⟨some (inl .readTag),(none,qI0),
       cS (TS.mk inp [] [] ((delimit y).reverse++oR_) []).k_ nSb⟩)
      (y.length+1):=by
    intro inp y;induction y with
    | nil =>
     intro oR_ b
     have hs : stepM ⟨some (inl .encRaw),(b,qI0),
       cS (TS.mk inp [] [] oR_ []).k_ nSb⟩ =
       some ⟨some (inl .readTag),(none,qI0),
        cS (TS.mk inp [] [] (false::oR_) []).k_ nSb⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,hN_,
       tN_,iN_,cF_,osI]
      congr 1;rw [uCI,TS.u2,uCI,TS.u3];rfl
     simpa [delimit] using eSt hs
    | cons x xs ih =>
     intro oR_ b
     have hs : stepM ⟨some (inl .encRaw),(b,qI0),
       cS (TS.mk inp [] (x::xs) oR_ []).k_ nSb⟩ =
       some ⟨some (inl .encRaw),(some x,qI0),
        cS (TS.mk inp [] xs (x::true::oR_) []).k_ nSb⟩ := by
      simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,hC_,
       tC_,iS_,cT_,gD_,osI]
      congr 1;rw [uCI,TS.u2,uCI,TS.u3,
       uCI,TS.u3];rfl
     have hr : (delimit (x::xs)).reverse++oR_=(delimit xs).reverse++(x::true::oR_):=by
      rw [dRC,aA_];rfl
     rw [hr];exact eMo (eST hs (ih (x::true::oR_) (some x))) (by simp)
   have hscanSome : ∀ (s acc blk rest oR_ : List Bool) (b : Option Bool),
     scB acc s=some (blk,rest) →
     EvT stepM
      ⟨some (inl .readTag),(b,qI0),
       cS (TS.mk s acc [] oR_ []).k_ nSb⟩
      (some ⟨some (inl .revCur),(some false,qI0),
       cS (TS.mk rest blk.reverse [] oR_ []).k_ nSb⟩)
      (blk.length - acc.length+1):=by
    intro s
    induction hn : s.length using Nat.strongRecOn generalizing s with
    | ind n ih =>
     intro acc blk rest oR_ b h;subst hn
     cases s with
     | nil=>simp [scB] at h
     | cons a t =>
      cases a with
      | false =>
       simp only [scB,osI,Prod.mk.injEq] at h
       rcases h with ⟨rfl,rfl⟩
       have hs : stepM ⟨some (inl .readTag),(b,qI0),
         cS (TS.mk (false::t) acc [] oR_ []).k_ nSb⟩ =
         some ⟨some (inl .revCur),(some false,qI0),
          cS (TS.mk t acc [] oR_ []).k_ nSb⟩ := by
        simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,
         hC_,tC_,osI]
        have hf1 : (some false == some true)=false:=rfl
        have hf2 : (some false == some false)=true:=rfl
        rw [hf1,hf2];simp only [cF_,cT_]
        congr 1;rw [uCI,TS.u0]
       simpa using eSt hs
      | true =>
       cases t with
       | nil=>simp [scB] at h
       | cons x rest' =>
        simp only [scB] at h
        have ⟨_,hle⟩ := scBL h;simp only [lC_] at hle
        have hs : stepM ⟨some (inl .readTag),(b,qI0),
          cS (TS.mk (true::x::rest') acc [] oR_ []).k_ nSb⟩ =
          some ⟨some (inl .readTag),(some x,qI0),
           cS (TS.mk rest' (x::acc) [] oR_ []).k_ nSb⟩ := by
         simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,
          hC_,tC_,bT_,cT_,osI]
         rw [uCI,TS.u0]
         simp only [cS,TS.k_,hC_,tC_,
          iS_,cT_,gD_]
         congr 1;rw [uCI,TS.u0,uCI,TS.u1];rfl
        have hrest:=ih rest'.length (by simp) rest' rfl (x::acc) blk rest oR_ (some x) h
        exact eMo (eST hs hrest) (by simp only [lC_];omega)
   have hscanNone : ∀ (s acc oR_ : List Bool) (b : Option Bool),
     scB acc s=none →
     EvT stepM
      ⟨some (inl .readTag),(b,qI0),
       cS (TS.mk s acc [] oR_ []).k_ nSb⟩
      (some ⟨some (inl .revOut),(none,qI0),
       cS (TS.mk [] [] [] oR_ []).k_ nSb⟩)
      (s.length+acc.length+2):=by
    intro s
    induction hn : s.length using Nat.strongRecOn generalizing s with
    | ind n ih =>
     intro acc oR_ b h;subst hn
     cases s with
     | nil =>
      have hs : stepM ⟨some (inl .readTag),(b,qI0),
        cS (TS.mk [] acc [] oR_ []).k_ nSb⟩ =
        some ⟨some (inl .drainCur),(none,qI0),
         cS (TS.mk [] acc [] oR_ []).k_ nSb⟩ := by
       simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,
        hN_,tN_,osI]
       have h1 : ((none : Option Bool) == some true)=false:=rfl
       have h2 : ((none : Option Bool) == some false)=false:=rfl
       rw [h1,h2];simp only [cF_]
       congr 1;rw [uCI,TS.u0]
      exact eMo (eST hs (hdrain [] acc oR_ [] none)) (by simp)
     | cons a t =>
      cases a with
      | false=>simp [scB] at h
      | true =>
       cases t with
       | nil =>
        have hs : stepM ⟨some (inl .readTag),(b,qI0),
          cS (TS.mk [true] acc [] oR_ []).k_ nSb⟩ =
          some ⟨some (inl .drainCur),(none,qI0),
           cS (TS.mk [] acc [] oR_ []).k_ nSb⟩ := by
         simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,
          hC_,tC_,bT_,cT_,osI]
         rw [uCI,TS.u0]
         simp only [cS,TS.k_,hN_,tN_,
          iN_,cF_]
         rw [uCI,TS.u0]
        exact eMo (eST hs (hdrain [] acc oR_ [] none)) (by simp)
       | cons x rest' =>
        simp only [scB] at h
        have hs : stepM ⟨some (inl .readTag),(b,qI0),
          cS (TS.mk (true::x::rest') acc [] oR_ []).k_ nSb⟩ =
          some ⟨some (inl .readTag),(some x,qI0),
           cS (TS.mk rest' (x::acc) [] oR_ []).k_ nSb⟩ := by
         simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,
          hC_,tC_,bT_,cT_,osI]
         rw [uCI,TS.u0]
         simp only [cS,TS.k_,hC_,tC_,
          iS_,cT_,gD_]
         congr 1;rw [uCI,TS.u0,uCI,TS.u1];rfl
        have hrest:=ih rest'.length (by simp) rest' rfl (x::acc) oR_ (some x) h
        exact eMo (eST hs hrest) (by simp only [lC_];omega)
   let Cper:=hf.time.eval s0.length+(oBP hf).eval s0.length+3 * s0.length+7
   have hloop : ∀ (s oR_ : List Bool) (b : Option Bool),s.length ≤ s0.length →
     EvT stepM
      ⟨some (inl .readTag),(b,qI0),
       cS (TS.mk s [] [] oR_ []).k_ nSb⟩
      (some ⟨some (inl .revOut),(none,qI0),
       cS (TS.mk [] [] [] ((tagMapAux f s.length s).reverse++oR_) []).k_ nSb⟩)
      (s.length * Cper+2):=by
    intro s
    induction hn : s.length using Nat.strongRecOn generalizing s with
    | ind n ih =>
     intro oR_ b hle;subst hn
     cases hsc : scB [] s with
     | none =>
      have hres : tagMapAux f s.length s=[]:=by
       cases hlen : s.length with
       | zero=>rfl
       | succ m=>simp [tagMapAux,hsc]
      rw [hres,rN_,nA_]
      have h1:=hscanNone s [] oR_ b hsc
      simp only [lN_,add_zero] at h1
      have hmul : s.length ≤ s.length * Cper:=Nat.le_mul_of_pos_right _ (by dsimp [Cper];omega)
      exact eMo h1 (by omega)
     | some p =>
      rcases p with ⟨blk,rest⟩
      have ⟨hlen,_⟩ := scBL hsc
      simp only [lN_,nZ_] at hlen
      have h1:=hscanSome s [] blk rest oR_ b hsc
      simp only [lN_,nZ_] at h1
      have h2:=hrevCur rest blk.reverse [] oR_ (some false)
      simp only [rR_,aN_,lR_] at h2
      let m:=2 * blk.length+rest.length
      have hm : s.length=m+1:=by omega
      have hrest_eq:=tagMapAux_eq_of_ge f rest m rest.length (by omega) le_rfl
      have hpos : 1 ≤ 2 * blk.length+1:=by omega
      have hdist : s.length * Cper=(2 * blk.length+1) * Cper+rest.length * Cper:=by
       rw [hlen,Nat.add_mul]
      cases blk with
      | nil =>
       have hdisp : stepM ⟨some (inl .dispatch),(none,qI0),
         cS (TS.mk rest [] [] oR_ []).k_ nSb⟩ =
         some ⟨some (inl .readTag),(none,qI0),
          cS (TS.mk rest [] [] (false::oR_) []).k_ nSb⟩ := by
        simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,
         hN_,tN_,osI]
        have hf1 : ((none : Option Bool) == some true)=false:=rfl
        have hf2 : ((none : Option Bool) == some false)=false:=rfl
        rw [hf1,hf2];simp only [cF_]
        congr 1;rw [uCI,TS.u2,uCI,TS.u3];rfl
       have h5:=ih rest.length (by omega) rest rfl (false::oR_) none (by omega)
       have htm : tagMapAux f s.length s=delimit []++tagMapAux f rest.length rest:=by
        rw [hm,tagMapAux,hsc];dsimp only;rw [hrest_eq]
       rw [htm,rA_,aA_]
       simp only [delimit,rC_,rN_,nA_,List.singleton_append]
       exact eCh (eAp (eAp h1 h2) (eSt hdisp)) h5 (by dsimp [Cper] at *;omega)
      | cons tg x =>
       cases tg with
       | false =>
        have hdisp : stepM ⟨some (inl .dispatch),(none,qI0),
          cS (TS.mk rest [] (false::x) oR_ []).k_ nSb⟩ =
          some ⟨some (inl .encRaw),(some false,qI0),
           cS (TS.mk rest [] x oR_ []).k_ nSb⟩ := by
         simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,
          hC_,tC_,osI]
         have hf1 : (some false == some true)=false:=rfl
         have hf2 : (some false == some false)=true:=rfl
         rw [hf1,hf2];simp only [cF_,cT_]
         congr 1;rw [uCI,TS.u2]
        have h4:=hencRaw rest x oR_ (some false)
        have h5:=ih rest.length (by omega) rest rfl ((delimit x).reverse++oR_) none (by omega)
        have htm : tagMapAux f s.length s=delimit x++tagMapAux f rest.length rest:=by
         rw [hm,tagMapAux,hsc];dsimp only;rw [hrest_eq]
        rw [htm,rA_,aA_]
        have hx_le : x.length ≤ s0.length:=by simp only [lC_] at hlen;omega
        have hcost : ((false::x).length+1)+((false::x).length+1)+1+(x.length+1) ≤
          (2 * (false::x).length+1) * Cper:=by
         have:=Nat.le_mul_of_pos_left Cper hpos
         simp only [lC_] at hlen ⊢;dsimp [Cper] at *;omega
        exact eCh (eAp (eAp (eAp h1 h2) (eSt hdisp)) h4) h5 (by omega)
       | true =>
        have hdisp : stepM ⟨some (inl .dispatch),(none,qI0),
          cS (TS.mk rest [] (true::x) oR_ []).k_ nSb⟩ =
          some ⟨some (inl .toCurRev),(some true,qI0),
           cS (TS.mk rest [] x oR_ []).k_ nSb⟩ := by
         simp only [stepM,TM2.step,prog,stepAux,cS,TS.k_,
          hC_,tC_,bT_,cT_,osI]
         congr 1;rw [uCI,TS.u2]
        have h2b:=htoCurRev rest x [] oR_ (some true)
        simp only [aN_] at h2b
        have h2c:=hrevToF rest x.reverse oR_ [] none
        simp only [rR_,aN_,lR_,mN_,singleStk_nil] at h2c
        have h3_sub : EvT (TM2.step hf.tm.m)
          ⟨some hf.tm.main,qI0,sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun x)⟩
          (some ⟨none,qI0,sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun (f x))⟩)
          (hf.time.eval x.length):=by
         have ho:=hf.outputsFun x;let st:=ho.steps
         have h : (flip bind hf.tm.step)^[st] (some (initList hf.tm (List.map hf.inputAlphabet.invFun x))) =
           Option.map (haltList hf.tm) (some (List.map hf.outputAlphabet.invFun (f x))):=ho.evals_in_steps
         rw [iLS,mS_,hLS] at h
         exact ⟨⟨st,h⟩,ho.steps_le_m⟩
        have h3:=eLS prog hf.tm.m inr (inl .encF)
         (fun _=>rfl) none (TS.mk rest [] [] oR_ []).k_ h3_sub
        have h4:=hencF rest (f x) oR_ none
        have h5:=ih rest.length (by omega) rest rfl ((delimit (f x)).reverse++oR_) none (by omega)
        have htm : tagMapAux f s.length s=delimit (f x)++tagMapAux f rest.length rest:=by
         rw [hm,tagMapAux,hsc];dsimp only;rw [hrest_eq]
        rw [htm,rA_,aA_]
        have hx_le : x.length ≤ s0.length:=by simp only [lC_] at hlen;omega
        have ht_le : hf.time.eval x.length ≤ hf.time.eval s0.length:=poly_eval_mono hf.time hx_le
        have hout_le : (f x).length ≤ (oBP hf).eval s0.length :=
         (tOL hf x).trans (poly_eval_mono (oBP hf) (by dsimp [id];omega))
        have hcost : ((true::x).length+1)+((true::x).length+1)+1 +
          (x.length+1)+(x.length+1)+hf.time.eval x.length+((f x).length+1) ≤
          (2 * (true::x).length+1) * Cper:=by
         have:=Nat.le_mul_of_pos_left Cper hpos
         simp only [lC_] at hlen ⊢;dsimp [Cper] at *
         have h4x : 4 * x.length ≤ 3 * s0.length+x.length:=by omega
         have h1 : (2 * (x.length+1)+1) * Cper ≥ 1 * Cper+x.length * 1:=by
          have hC1 : 1 ≤ Cper:=by omega
          have hmul : (2 * (x.length+1)+1) * Cper=1 * Cper+(2 * x.length+2) * Cper:=by ring
          have h2 : (2 * x.length+2) * 1 ≤ (2 * x.length+2) * Cper:=Nat.mul_le_mul_left _ hC1
          omega
         omega
        exact eCh (eAp (eAp (eAp (eAp (eAp
         (eAp h1 h2) (eSt hdisp)) h2b) h2c) h3) h4) h5 (by omega)
   have houtLen : ∀ (s : List Bool),s.length ≤ s0.length →
     (tagMapAux f s.length s).length ≤ s.length * (2 * (oBP hf).eval s0.length+1):=by
    intro s
    induction hn : s.length using Nat.strongRecOn generalizing s with
    | ind n ih =>
     intro hle;subst hn
     cases hsc : scB [] s with
     | none =>
      have hres : tagMapAux f s.length s=[]:=by cases h : s.length <;> simp [tagMapAux,hsc]
      rw [hres];simp
     | some p =>
      rcases p with ⟨blk,rest⟩
      have ⟨hlen,_⟩ := scBL hsc;simp only [lN_,nZ_] at hlen
      let m:=2 * blk.length+rest.length
      have hm : s.length=m+1:=by omega
      have hrest_eq:=tagMapAux_eq_of_ge f rest m rest.length (by omega) le_rfl
      have hrest_le:=ih rest.length (by omega) rest rfl (by omega)
      have hpos : 0 < 2 * blk.length+1:=by omega
      have hadd : s.length * (2 * (oBP hf).eval s0.length+1) =
        (2 * blk.length+1) * (2 * (oBP hf).eval s0.length+1) +
        rest.length * (2 * (oBP hf).eval s0.length+1):=by rw [hlen,Nat.add_mul]
      cases blk with
      | nil =>
       have htm : tagMapAux f s.length s=delimit []++tagMapAux f rest.length rest:=by
        rw [hm,tagMapAux,hsc];dsimp only;rw [hrest_eq]
       rw [htm,lA_,lDl,hadd]
       simp only [lN_] at hlen hpos ⊢
       have:=Nat.le_mul_of_pos_left (2 * (oBP hf).eval s0.length+1) hpos
       omega
      | cons tg x =>
       cases tg with
       | false =>
        have htm : tagMapAux f s.length s=delimit x++tagMapAux f rest.length rest:=by
         rw [hm,tagMapAux,hsc];dsimp only;rw [hrest_eq]
        rw [htm,lA_,lDl,hadd]
        have h1 : 2 * x.length+1 ≤ (2 * (false::x).length+1) * (2 * (oBP hf).eval s0.length+1):=by
         have h2 : 1 ≤ 2 * (oBP hf).eval s0.length+1:=by omega
         have:=Nat.mul_le_mul_left (2 * (false::x).length+1) h2
         simp only [lC_] at this ⊢;omega
        omega
       | true =>
        have htm : tagMapAux f s.length s=delimit (f x)++tagMapAux f rest.length rest:=by
         rw [hm,tagMapAux,hsc];dsimp only;rw [hrest_eq]
        rw [htm,lA_,lDl,hadd]
        have hf_le : (f x).length ≤ (oBP hf).eval s0.length :=
         (tOL hf x).trans (poly_eval_mono (oBP hf) (by simp only [lC_] at hlen;dsimp [id];omega))
        have:=Nat.le_mul_of_pos_left (2 * (oBP hf).eval s0.length+1) hpos
        omega
   have hmain:=hloop s0 [] none le_rfl
   simp only [aN_] at hmain
   have hrev:=hrevOut (tMp_ f s0).reverse [] none
   simp only [rR_,aN_,lR_] at hrev
   have hl:=houtLen s0 le_rfl
   have hT : Tpoly.eval s0.length =
     s0.length * (hf.time.eval s0.length+3 * (oBP hf).eval s0.length+3 * s0.length+8)+3:=by
    simp [Tpoly]
   have hsum : s0.length * Cper+s0.length * (2 * (oBP hf).eval s0.length+1) =
     s0.length * (hf.time.eval s0.length+3 * (oBP hf).eval s0.length+3 * s0.length+8):=by
    dsimp [Cper];ring
   have hlen' : (tMp_ f s0).length ≤ s0.length * (2 * (oBP hf).eval s0.length+1):=hl
   have hall:=eCh (m:=Tpoly.eval s0.length) hmain hrev (by omega)
   refine ⟨⟨hall.steps,?_⟩,hall.steps_le_m⟩
   have hinit : initList {
      K:=Fin 5 ⊕ hf.tm.K,k₀ := inl 0,k₁ := inl 4,
      Γ := sumΓ (fun _ : Fin 5=>Bool) hf.tm.Γ,Λ := TL_ ⊕ hf.tm.Λ,
      main:=inl .readTag,σ := Option Bool × hf.tm.σ,
      initialState:=(none,qI0),m:=prog
     } (List.map (Equiv.refl Bool).invFun s0) =
     ⟨some (inl .readTag),(none,qI0),
      cS (TS.mk s0 [] [] [] []).k_ nSb⟩ := by
    unfold initList;congr 1;funext k
    cases k with
    | inl i=>fin_cases i <;> simp [cS,TS.k_]
    | inr j=>simp [cS,nSb]
   have hhalt : Option.map (haltList {
      K:=Fin 5 ⊕ hf.tm.K,k₀ := inl 0,k₁ := inl 4,
      Γ := sumΓ (fun _ : Fin 5=>Bool) hf.tm.Γ,Λ := TL_ ⊕ hf.tm.Λ,
      main:=inl .readTag,σ := Option Bool × hf.tm.σ,
      initialState:=(none,qI0),m:=prog
     }) (some (List.map (Equiv.refl Bool).invFun (tMp_ f s0))) =
     some ⟨none,(none,qI0),
      cS (TS.mk [] [] [] [] (tMp_ f s0)).k_ nSb⟩ := by
    simp only [mS_];congr 1;unfold haltList;congr 1;funext k
    cases k with
    | inl i=>fin_cases i <;> simp [cS,TS.k_]
    | inr j=>simp [cS,nSb]
   exact Eq.trans (congrArg (fun c=>(flip bind stepM)^[hall.steps] (some c)) hinit)
    (Eq.trans hall.evals_in_steps hhalt.symm)
 }⟩
def invCheckLoop (f : List Bool → List Bool) (y : List Bool) : ℕ → List Bool → List Bool
 | 0,_=>[]
 | fuel+1,s =>
  match scB [] s with
  | none=>[]
  | some (x,rest)=>if f x == y then x else invCheckLoop f y fuel rest
lemma invCheckLoop_eq_of_ge (f : List Bool → List Bool) (y : List Bool) :
   ∀ (s : List Bool) (f₁ f₂ : ℕ),s.length ≤ f₁ → s.length ≤ f₂ →
     invCheckLoop f y f₁ s=invCheckLoop f y f₂ s:=by
 intro s
 induction hn : s.length using Nat.strongRecOn generalizing s with
 | ind n ih =>
   intro f₁ f₂ h1 h2;subst hn
   cases hsc : scB [] s with
   | none=>cases f₁ <;> cases f₂ <;> simp [invCheckLoop,hsc]
   | some p =>
     rcases p with ⟨x,rest⟩
     have ⟨hlen,_⟩ := scBL hsc;simp only [lN_,nZ_] at hlen
     cases f₁ with
     | zero=>omega
     | succ f₁' =>
       cases f₂ with
       | zero=>omega
       | succ f₂' =>
         simp only [invCheckLoop,hsc]
         split_ifs
         · rfl
         · exact ih rest.length (by omega) rest rfl f₁' f₂' (by omega) (by omega)
def iCk_ (f : List Bool → List Bool) (s : List Bool) : List Bool :=
 match scB [] s with
 | none=>[]
 | some (y,rest)=>invCheckLoop f y rest.length rest
lemma invCheckLoop_encodeBlocks (f : List Bool → List Bool) (y : List Bool) (cands : List (List Bool)) :
   invCheckLoop f y (encB cands).length (encB cands) =
     (cands.find? (fun x=>f x == y)).getD []:=by
 induction cands with
 | nil=>rfl
 | cons x xs ih =>
   have hsc : scB [] (encB (x::xs))=some (x,encB xs):=by
     simpa [encB] using scBD [] x (encB xs)
   have hlen : (encB (x::xs)).length=2 * x.length+1+(encB xs).length:=by
     simp [encB]
   obtain ⟨m,hm⟩ : ∃ m,(encB (x::xs)).length=m+1 :=
     ⟨2 * x.length+(encB xs).length,by omega⟩
   rw [hm,invCheckLoop,hsc];dsimp only
   rw [List.find?_cons]
   cases hfx : (f x == y)
   · simp only [Bool.false_eq_true,↓reduceIte]
     rw [invCheckLoop_eq_of_ge f y (encB xs) m (encB xs).length (by omega) le_rfl]
     exact ih
   · simp
lemma invCheck_encodeBlocks (f : List Bool → List Bool) (y : List Bool) (cands : List (List Bool)) :
  iCk_ f (encB (y::cands))=(cands.find? (fun x=>f x == y)).getD []:=by
 unfold iCk_
 have hsc : scB [] (encB (y::cands))=some (y,encB cands):=by
  simpa [encB] using scBD [] y (encB cands)
 rw [hsc]
 exact invCheckLoop_encodeBlocks f y cands
inductive CL_
 | readY | revY | readX | revX | cmpY | missDrainF | missDrainX | missRestY
 | winDrainInp | winDrainY | winDrainYTmp | winRevX | winOut
 | failDrainCur | failDrainY | failHalt
deriving DecidableEq
def chkLabelEquiv : CL_ ≃ Fin 16 where
 toFun
  | .readY=>0 | .revY=>1 | .readX=>2 | .revX=>3 | .cmpY=>4
  | .missDrainF=>5 | .missDrainX=>6 | .missRestY=>7
  | .winDrainInp=>8 | .winDrainY=>9 | .winDrainYTmp=>10
  | .winRevX=>11 | .winOut=>12
  | .failDrainCur=>13 | .failDrainY=>14 | .failHalt=>15
 invFun x:=match x.val with
  | 0 => .readY | 1 => .revY | 2 => .readX | 3 => .revX | 4 => .cmpY
  | 5 => .missDrainF | 6 => .missDrainX | 7 => .missRestY
  | 8 => .winDrainInp | 9 => .winDrainY | 10 => .winDrainYTmp
  | 11 => .winRevX | 12 => .winOut
  | 13 => .failDrainCur | 14 => .failDrainY | _ => .failHalt
 left_inv x:=by cases x <;> rfl
 right_inv x:=by fin_cases x <;> rfl
instance : Fintype CL_:=Fintype.ofEquiv (Fin 16) chkLabelEquiv.symm
structure CS where
 inp : List Bool
 cR_ : List Bool
 yS_ : List Bool
 yTmp : List Bool
 xSave : List Bool
 out : List Bool
def CS.k_ (st : CS) : Fin 6 → List Bool
 | ⟨0,_⟩ => st.inp | ⟨1,_⟩ => st.cR_ | ⟨2,_⟩ => st.yS_
 | ⟨3,_⟩ => st.yTmp | ⟨4,_⟩ => st.xSave | ⟨5,_⟩ => st.out
lemma CS.u0 (st : CS) (v : List Bool) : update st.k_ 0 v={ st with inp:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma CS.u1 (st : CS) (v : List Bool) : update st.k_ 1 v={ st with cR_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma CS.u2 (st : CS) (v : List Bool) : update st.k_ 2 v={ st with yS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma CS.u3 (st : CS) (v : List Bool) : update st.k_ 3 v={ st with yTmp:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma CS.u4 (st : CS) (v : List Bool) : update st.k_ 4 v={ st with xSave:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma CS.u5 (st : CS) (v : List Bool) : update st.k_ 5 v={ st with out:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma tm2_invCheck {f : List Bool → List Bool}
   (hf : TM2ComputableInPolyTime id id f) :
   Nonempty (TM2ComputableInPolyTime id id (iCk_ f)):=by
 let qI0:=hf.tm.initialState
 let _ : DecidableEq hf.tm.K:=hf.tm.kDecidableEq
 let _ : Fintype hf.tm.K:=hf.tm.kFin
 let _ : Fintype hf.tm.Λ := hf.tm.ΛFin
 let _ : Fintype hf.tm.σ := hf.tm.σFin
 let _ : Fintype (hf.tm.Γ hf.tm.k₀):=hf.tm.Γk₀Fin
 let prog : CL_ ⊕ hf.tm.Λ →
     TM2.Stmt (sumΓ (fun _ : Fin 6=>Bool) hf.tm.Γ) (CL_ ⊕ hf.tm.Λ) ((Option Bool × Option Bool) × hf.tm.σ)
   | inl .readY =>
     pop (inl 0) (fun s o=>((o,s.1.2),s.2)) <|
       branch (fun s=>s.1.1 == some true)
         (pop (inl 0) (fun s o=>((o,s.1.2),s.2)) <|
           branch (fun s=>s.1.1.isSome)
             (push (inl 1) (fun s=>s.1.1.getD false)<|goto (fun _=>inl .readY))
             (goto (fun _=>inl .failDrainCur)))
         (branch (fun s=>s.1.1 == some false)
           (goto (fun _=>inl .revY))
           (goto (fun _=>inl .failDrainCur)))
   | inl .revY =>
     pop (inl 1) (fun s o=>((o,s.1.2),s.2)) <|
       branch (fun s=>s.1.1.isSome)
         (push (inl 2) (fun s=>s.1.1.getD false)<|goto (fun _=>inl .revY))
         (goto (fun _=>inl .readX))
   | inl .readX =>
     pop (inl 0) (fun s o=>((o,s.1.2),s.2)) <|
       branch (fun s=>s.1.1 == some true)
         (pop (inl 0) (fun s o=>((o,s.1.2),s.2)) <|
           branch (fun s=>s.1.1.isSome)
             (push (inl 1) (fun s=>s.1.1.getD false)<|goto (fun _=>inl .readX))
             (goto (fun _=>inl .failDrainCur)))
         (branch (fun s=>s.1.1 == some false)
           (goto (fun _=>inl .revX))
           (goto (fun _=>inl .failDrainCur)))
   | inl .revX =>
     pop (inl 1) (fun s o=>((o,s.1.2),s.2)) <|
       branch (fun s=>s.1.1.isSome)
         (push (inl 4) (fun s=>s.1.1.getD false) <|
           push (inr hf.tm.k₀) (fun s=>hf.inputAlphabet.invFun (s.1.1.getD false)) <|
             goto (fun _=>inl .revX))
         (load (fun s=>((none,none),s.2))<|goto (fun _=>inr hf.tm.main))
   | inl .cmpY =>
     pop (inr hf.tm.k₁) (fun s o=>((o.map hf.outputAlphabet,s.1.2),s.2)) <|
       pop (inl 2) (fun s o=>((s.1.1,o),s.2)) <|
         branch (fun s=>s.1.1 == s.1.2)
           (branch (fun s=>s.1.2.isSome)
             (push (inl 3) (fun s=>s.1.2.getD false)<|goto (fun _=>inl .cmpY))
             (goto (fun _=>inl .winDrainInp)))
           (branch (fun s=>s.1.2.isSome)
             (push (inl 3) (fun s=>s.1.2.getD false)<|goto (fun _=>inl .missDrainF))
             (goto (fun _=>inl .missDrainF)))
   | inl .missDrainF =>
     pop (inr hf.tm.k₁) (fun s o=>((o.map hf.outputAlphabet,s.1.2),s.2)) <|
       branch (fun s=>s.1.1.isSome) (goto (fun _=>inl .missDrainF)) (goto (fun _=>inl .missDrainX))
   | inl .missDrainX =>
     pop (inl 4) (fun s o=>((o,s.1.2),s.2)) <|
       branch (fun s=>s.1.1.isSome) (goto (fun _=>inl .missDrainX)) (goto (fun _=>inl .missRestY))
   | inl .missRestY =>
     pop (inl 3) (fun s o=>((o,s.1.2),s.2)) <|
       branch (fun s=>s.1.1.isSome)
         (push (inl 2) (fun s=>s.1.1.getD false)<|goto (fun _=>inl .missRestY))
         (load (fun s=>((none,none),s.2))<|goto (fun _=>inl .readX))
   | inl .winDrainInp =>
     pop (inl 0) (fun s o=>((o,s.1.2),s.2)) <|
       branch (fun s=>s.1.1.isSome) (goto (fun _=>inl .winDrainInp)) (goto (fun _=>inl .winDrainY))
   | inl .winDrainY =>
     pop (inl 2) (fun s o=>((o,s.1.2),s.2)) <|
       branch (fun s=>s.1.1.isSome) (goto (fun _=>inl .winDrainY)) (goto (fun _=>inl .winDrainYTmp))
   | inl .winDrainYTmp =>
     pop (inl 3) (fun s o=>((o,s.1.2),s.2)) <|
       branch (fun s=>s.1.1.isSome) (goto (fun _=>inl .winDrainYTmp)) (goto (fun _=>inl .winRevX))
   | inl .winRevX =>
     pop (inl 4) (fun s o=>((o,s.1.2),s.2)) <|
       branch (fun s=>s.1.1.isSome)
         (push (inl 1) (fun s=>s.1.1.getD false)<|goto (fun _=>inl .winRevX))
         (goto (fun _=>inl .winOut))
   | inl .winOut =>
     pop (inl 1) (fun s o=>((o,s.1.2),s.2)) <|
       branch (fun s=>s.1.1.isSome)
         (push (inl 5) (fun s=>s.1.1.getD false)<|goto (fun _=>inl .winOut))
         (load (fun s=>((none,none),s.2)) halt)
   | inl .failDrainCur =>
     pop (inl 1) (fun s o=>((o,s.1.2),s.2)) <|
       branch (fun s=>s.1.1.isSome) (goto (fun _=>inl .failDrainCur)) (goto (fun _=>inl .failDrainY))
   | inl .failDrainY =>
     pop (inl 2) (fun s o=>((o,s.1.2),s.2)) <|
       branch (fun s=>s.1.1.isSome) (goto (fun _=>inl .failDrainY)) (goto (fun _=>inl .failHalt))
   | inl .failHalt =>
     load (fun s=>((none,none),s.2)) halt
   | inr l=>lSt inr (inl .cmpY) (hf.tm.m l)
 let Tpoly : Polynomial ℕ :=
   (Polynomial.X+Polynomial.C 1) * (hf.time+oBP hf+Polynomial.C 5 * Polynomial.X+Polynomial.C 12) +
     Polynomial.C 10
 refine ⟨{
   tm:={
     K:=Fin 6 ⊕ hf.tm.K,k₀ := inl 0,k₁ := inl 5,
     Γ := sumΓ (fun _ : Fin 6=>Bool) hf.tm.Γ,Λ := CL_ ⊕ hf.tm.Λ,
     main:=inl .readY,σ := (Option Bool × Option Bool) × hf.tm.σ,
     initialState:=((none,none),qI0),m:=prog
   }
   inputAlphabet:=Equiv.refl Bool
   outputAlphabet:=Equiv.refl Bool
   time:=Tpoly
   outputsFun:=fun s0=>by
     let sC:=TM2.step prog
     let nSb : ∀ k : hf.tm.K,List (hf.tm.Γ k):=fun _=>[]
     have hfailY : ∀ (y : List Bool) (v : Option Bool × Option Bool),
         EvT sC
           ⟨some (inl .failDrainY),(v,qI0),cS (CS.mk [] [] y [] [] []).k_ nSb⟩
           (some ⟨none,((none,none),qI0),cS (CS.mk [] [] [] [] [] []).k_ nSb⟩)
           (y.length+2):=by
       intro y;induction y with
       | nil =>
         intro v
         have hs1 : sC ⟨some (inl .failDrainY),(v,qI0),cS (CS.mk [] [] [] [] [] []).k_ nSb⟩ =
             some ⟨some (inl .failHalt),((none,v.2),qI0),cS (CS.mk [] [] [] [] [] []).k_ nSb⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hN_,
             tN_,iN_,cF_,osI]
           congr 1;rw [uCI,CS.u2]
         have hs2 : sC ⟨some (inl .failHalt),((none,v.2),qI0),cS (CS.mk [] [] [] [] [] []).k_ nSb⟩ =
             some ⟨none,((none,none),qI0),cS (CS.mk [] [] [] [] [] []).k_ nSb⟩ := rfl
         simpa using eAp (eSt hs1) (eSt hs2)
       | cons x xs ih =>
         intro v
         have hs : sC ⟨some (inl .failDrainY),(v,qI0),cS (CS.mk [] [] (x::xs) [] [] []).k_ nSb⟩ =
             some ⟨some (inl .failDrainY),((some x,v.2),qI0),cS (CS.mk [] [] xs [] [] []).k_ nSb⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,
             tC_,iS_,cT_,osI]
           congr 1;rw [uCI,CS.u2]
         exact eMo (eST hs (ih (some x,v.2))) (by simp)
     have hfailCur : ∀ (cur y : List Bool) (v : Option Bool × Option Bool),
         EvT sC
           ⟨some (inl .failDrainCur),(v,qI0),cS (CS.mk [] cur y [] [] []).k_ nSb⟩
           (some ⟨none,((none,none),qI0),cS (CS.mk [] [] [] [] [] []).k_ nSb⟩)
           (cur.length+y.length+3):=by
       intro cur;induction cur with
       | nil =>
         intro y v
         have hs : sC ⟨some (inl .failDrainCur),(v,qI0),cS (CS.mk [] [] y [] [] []).k_ nSb⟩ =
             some ⟨some (inl .failDrainY),((none,v.2),qI0),cS (CS.mk [] [] y [] [] []).k_ nSb⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hN_,
             tN_,iN_,cF_,osI]
           congr 1;rw [uCI,CS.u1]
         exact eMo (eST hs (hfailY y (none,v.2))) (by simp)
       | cons x xs ih =>
         intro y v
         have hs : sC ⟨some (inl .failDrainCur),(v,qI0),cS (CS.mk [] (x::xs) y [] [] []).k_ nSb⟩ =
             some ⟨some (inl .failDrainCur),((some x,v.2),qI0),cS (CS.mk [] xs y [] [] []).k_ nSb⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,
             tC_,iS_,cT_,osI]
           congr 1;rw [uCI,CS.u1]
         exact eMo (eST hs (ih y (some x,v.2))) (by simp)
     have hwinOut : ∀ (cur acc : List Bool) (v : Option Bool × Option Bool),
         EvT sC
           ⟨some (inl .winOut),(v,qI0),cS (CS.mk [] cur [] [] [] acc).k_ nSb⟩
           (some ⟨none,((none,none),qI0),cS (CS.mk [] [] [] [] [] (cur.reverse++acc)).k_ nSb⟩)
           (cur.length+1):=by
       intro cur;induction cur with
       | nil =>
         intro acc v
         simpa using eSt (by simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,
           hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,CS.u1])
       | cons x xs ih =>
         intro acc v
         have hs : sC ⟨some (inl .winOut),(v,qI0),cS (CS.mk [] (x::xs) [] [] [] acc).k_ nSb⟩ =
             some ⟨some (inl .winOut),((some x,v.2),qI0),cS (CS.mk [] xs [] [] [] (x::acc)).k_ nSb⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,
             tC_,iS_,cT_,gD_,osI]
           congr 1;rw [uCI,CS.u1,uCI,CS.u5];rfl
         have hr : (x::xs).reverse++acc=xs.reverse++(x::acc):=by simp
         rw [hr];exact eMo (eST hs (ih (x::acc) (some x,v.2))) (by simp)
     have hwinRevX : ∀ (xSave cur : List Bool) (v : Option Bool × Option Bool),
         EvT sC
           ⟨some (inl .winRevX),(v,qI0),cS (CS.mk [] cur [] [] xSave []).k_ nSb⟩
           (some ⟨some (inl .winOut),((none,v.2),qI0),cS (CS.mk [] (xSave.reverse++cur) [] [] [] []).k_ nSb⟩)
           (xSave.length+1):=by
       intro xSave;induction xSave with
       | nil =>
         intro cur v
         simpa using eSt (by simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,
           hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,CS.u4])
       | cons x xs ih =>
         intro cur v
         have hs : sC ⟨some (inl .winRevX),(v,qI0),cS (CS.mk [] cur [] [] (x::xs) []).k_ nSb⟩ =
             some ⟨some (inl .winRevX),((some x,v.2),qI0),cS (CS.mk [] (x::cur) [] [] xs []).k_ nSb⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,
             tC_,iS_,cT_,gD_,osI]
           congr 1;rw [uCI,CS.u4,uCI,CS.u1];rfl
         have hr : (x::xs).reverse++cur=xs.reverse++(x::cur):=by simp
         rw [hr];exact eMo (eST hs (ih (x::cur) (some x,v.2))) (by simp)
     have hwinDrainYTmp : ∀ (yTmp xSave : List Bool) (v : Option Bool × Option Bool),
         EvT sC
           ⟨some (inl .winDrainYTmp),(v,qI0),cS (CS.mk [] [] [] yTmp xSave []).k_ nSb⟩
           (some ⟨some (inl .winRevX),((none,v.2),qI0),cS (CS.mk [] [] [] [] xSave []).k_ nSb⟩)
           (yTmp.length+1):=by
       intro yTmp;induction yTmp with
       | nil =>
         intro xSave v
         simpa using eSt (by simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,
           hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,CS.u3])
       | cons x xs ih =>
         intro xSave v
         have hs : sC ⟨some (inl .winDrainYTmp),(v,qI0),cS (CS.mk [] [] [] (x::xs) xSave []).k_ nSb⟩ =
             some ⟨some (inl .winDrainYTmp),((some x,v.2),qI0),cS (CS.mk [] [] [] xs xSave []).k_ nSb⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,
             tC_,iS_,cT_,osI]
           congr 1;rw [uCI,CS.u3]
         exact eMo (eST hs (ih xSave (some x,v.2))) (by simp)
     have hwinDrainY : ∀ (y yTmp xSave : List Bool) (v : Option Bool × Option Bool),
         EvT sC
           ⟨some (inl .winDrainY),(v,qI0),cS (CS.mk [] [] y yTmp xSave []).k_ nSb⟩
           (some ⟨some (inl .winDrainYTmp),((none,v.2),qI0),cS (CS.mk [] [] [] yTmp xSave []).k_ nSb⟩)
           (y.length+1):=by
       intro y;induction y with
       | nil =>
         intro yTmp xSave v
         exact eSt (by simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,
           hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,CS.u2])
       | cons x xs ih =>
         intro yTmp xSave v
         have hs : sC ⟨some (inl .winDrainY),(v,qI0),cS (CS.mk [] [] (x::xs) yTmp xSave []).k_ nSb⟩ =
             some ⟨some (inl .winDrainY),((some x,v.2),qI0),cS (CS.mk [] [] xs yTmp xSave []).k_ nSb⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,
             tC_,iS_,cT_,osI]
           congr 1;rw [uCI,CS.u2]
         exact eMo (eST hs (ih yTmp xSave (some x,v.2))) (by simp)
     have hwinDrainInp : ∀ (inp y yTmp xSave : List Bool) (v : Option Bool × Option Bool),
         EvT sC
           ⟨some (inl .winDrainInp),(v,qI0),cS (CS.mk inp [] y yTmp xSave []).k_ nSb⟩
           (some ⟨some (inl .winDrainY),((none,v.2),qI0),cS (CS.mk [] [] y yTmp xSave []).k_ nSb⟩)
           (inp.length+1):=by
       intro inp;induction inp with
       | nil =>
         intro y yTmp xSave v
         exact eSt (by simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,
           hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,CS.u0])
       | cons x xs ih =>
         intro y yTmp xSave v
         have hs : sC ⟨some (inl .winDrainInp),(v,qI0),cS (CS.mk (x::xs) [] y yTmp xSave []).k_ nSb⟩ =
             some ⟨some (inl .winDrainInp),((some x,v.2),qI0),cS (CS.mk xs [] y yTmp xSave []).k_ nSb⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,
             tC_,iS_,cT_,osI]
           congr 1;rw [uCI,CS.u0]
         exact eMo (eST hs (ih y yTmp xSave (some x,v.2))) (by simp)
     have hmissRestY : ∀ (inp yTmp y : List Bool) (v : Option Bool × Option Bool),
         EvT sC
           ⟨some (inl .missRestY),(v,qI0),cS (CS.mk inp [] y yTmp [] []).k_ nSb⟩
           (some ⟨some (inl .readX),((none,none),qI0),cS (CS.mk inp [] (yTmp.reverse++y) [] [] []).k_ nSb⟩)
           (yTmp.length+1):=by
       intro inp yTmp;induction yTmp with
       | nil =>
         intro y v
         simpa using eSt (by simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,
           hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,CS.u3])
       | cons x xs ih =>
         intro y v
         have hs : sC ⟨some (inl .missRestY),(v,qI0),cS (CS.mk inp [] y (x::xs) [] []).k_ nSb⟩ =
             some ⟨some (inl .missRestY),((some x,v.2),qI0),cS (CS.mk inp [] (x::y) xs [] []).k_ nSb⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,
             tC_,iS_,cT_,gD_,osI]
           congr 1;rw [uCI,CS.u3,uCI,CS.u2];rfl
         have hr : (x::xs).reverse++y=xs.reverse++(x::y):=by simp
         rw [hr];exact eMo (eST hs (ih (x::y) (some x,v.2))) (by simp)
     have hmissDrainX : ∀ (inp y yTmp xSave : List Bool) (v : Option Bool × Option Bool),
         EvT sC
           ⟨some (inl .missDrainX),(v,qI0),cS (CS.mk inp [] y yTmp xSave []).k_ nSb⟩
           (some ⟨some (inl .missRestY),((none,v.2),qI0),cS (CS.mk inp [] y yTmp [] []).k_ nSb⟩)
           (xSave.length+1):=by
       intro inp y yTmp xSave;induction xSave with
       | nil =>
         intro v
         simpa using eSt (by simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,
           hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,CS.u4])
       | cons x xs ih =>
         intro v
         have hs : sC ⟨some (inl .missDrainX),(v,qI0),cS (CS.mk inp [] y yTmp (x::xs) []).k_ nSb⟩ =
             some ⟨some (inl .missDrainX),((some x,v.2),qI0),cS (CS.mk inp [] y yTmp xs []).k_ nSb⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,
             tC_,iS_,cT_,osI]
           congr 1;rw [uCI,CS.u4]
         exact eMo (eST hs (ih (some x,v.2))) (by simp)
     have hmissDrainF : ∀ (inp y yTmp xSave fy : List Bool) (v : Option Bool × Option Bool),
         EvT sC
           ⟨some (inl .missDrainF),(v,qI0),
             cS (CS.mk inp [] y yTmp xSave []).k_ (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun fy))⟩
           (some ⟨some (inl .missDrainX),((none,v.2),qI0),
             cS (CS.mk inp [] y yTmp xSave []).k_ nSb⟩)
           (fy.length+1):=by
       intro inp y yTmp xSave fy;induction fy with
       | nil =>
         intro v
         have hs : sC ⟨some (inl .missDrainF),(v,qI0),
             cS (CS.mk inp [] y yTmp xSave []).k_ (sSk hf.tm.k₁ [])⟩ =
             some ⟨some (inl .missDrainX),((none,v.2),qI0),
               cS (CS.mk inp [] y yTmp xSave []).k_ nSb⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,singleStk_self,hN_,
             tN_,m0_,iN_,cF_,osI]
           congr 1;rw [uCR,update_singleStk_self,singleStk_nil]
         exact eSt hs
       | cons x xs ih =>
         intro v
         have hinv : hf.outputAlphabet (hf.outputAlphabet.invFun x)=x:=hf.outputAlphabet.right_inv x
         have hs : sC ⟨some (inl .missDrainF),(v,qI0),
             cS (CS.mk inp [] y yTmp xSave []).k_ (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun (x::xs)))⟩ =
             some ⟨some (inl .missDrainF),((some x,v.2),qI0),
               cS (CS.mk inp [] y yTmp xSave []).k_ (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun xs))⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,singleStk_self,mC_,
             hC_,tC_,mS_,hinv,iS_,cT_,osI]
           congr 1;rw [uCR,update_singleStk_self]
         exact eMo (eST hs (ih (some x,v.2))) (by simp)
     have hcmpEq : ∀ (inp y yTmp xSave : List Bool) (v : Option Bool × Option Bool),
         EvT sC
           ⟨some (inl .cmpY),(v,qI0),
             cS (CS.mk inp [] y yTmp xSave []).k_ (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun y))⟩
           (some ⟨some (inl .winDrainInp),((none,none),qI0),
             cS (CS.mk inp [] [] (y.reverse++yTmp) xSave []).k_ nSb⟩)
           (y.length+1):=by
       intro inp y;induction y with
       | nil =>
         intro yTmp xSave v
         have hs : sC ⟨some (inl .cmpY),(v,qI0),
             cS (CS.mk inp [] [] yTmp xSave []).k_ (sSk hf.tm.k₁ [])⟩ =
             some ⟨some (inl .winDrainInp),((none,none),qI0),
               cS (CS.mk inp [] [] yTmp xSave []).k_ nSb⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,singleStk_self,hN_,
             tN_,m0_,osI]
           rw [uCR,update_singleStk_self,singleStk_nil]
           simp only [cS,CS.k_,hN_,tN_,bT_,
             cT_,iN_,cF_]
           congr 1;rw [uCI,CS.u2]
         simpa using eSt hs
       | cons x xs ih =>
         intro yTmp xSave v
         have hinv : hf.outputAlphabet (hf.outputAlphabet.invFun x)=x:=hf.outputAlphabet.right_inv x
         have hs : sC ⟨some (inl .cmpY),(v,qI0),
             cS (CS.mk inp [] (x::xs) yTmp xSave []).k_ (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun (x::xs)))⟩ =
             some ⟨some (inl .cmpY),((some x,some x),qI0),
               cS (CS.mk inp [] xs (x::yTmp) xSave []).k_ (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun xs))⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,singleStk_self,mC_,
             hC_,tC_,mS_,hinv,osI]
           rw [uCR,update_singleStk_self]
           simp only [cS,CS.k_,hC_,tC_,bT_,
             cT_,iS_,gD_]
           congr 1;rw [uCI,CS.u2,uCI,CS.u3];rfl
         have hr : (x::xs).reverse++yTmp=xs.reverse++(x::yTmp):=by simp
         rw [hr];exact eMo (eST hs (ih (x::yTmp) xSave (some x,some x))) (by simp)
     have hcmpNe : ∀ (inp fy y yTmp xSave : List Bool) (v : Option Bool × Option Bool),
         fy ≠ y →
         EvT sC
           ⟨some (inl .cmpY),(v,qI0),
             cS (CS.mk inp [] y yTmp xSave []).k_ (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun fy))⟩
           (some ⟨some (inl .readX),((none,none),qI0),
             cS (CS.mk inp [] (yTmp.reverse++y) [] [] []).k_ nSb⟩)
           (fy.length+y.length+xSave.length+yTmp.length+5):=by
       intro inp fy
       induction fy with
       | nil =>
         intro y yTmp xSave v hne
         cases y with
         | nil=>exact absurd rfl hne
         | cons b ys =>
           have hs : sC ⟨some (inl .cmpY),(v,qI0),
               cS (CS.mk inp [] (b::ys) yTmp xSave []).k_ (sSk hf.tm.k₁ [])⟩ =
               some ⟨some (inl .missDrainF),((none,some b),qI0),
                 cS (CS.mk inp [] ys (b::yTmp) xSave []).k_ nSb⟩ := by
             simp only [sC,TM2.step,prog,stepAux,cS,singleStk_self,hN_,
               tN_,m0_,osI]
             rw [uCR,update_singleStk_self,singleStk_nil]
             simp only [cS,CS.k_,hC_,tC_,iS_,
               gD_]
             have hne1 : ((none : Option Bool) == some b)=false:=rfl
             rw [hne1];simp only [cF_,cT_]
             congr 1;rw [uCI,CS.u2,uCI,CS.u3];rfl
           have h1:=hmissDrainF inp ys (b::yTmp) xSave [] (none,some b)
           have h2:=hmissDrainX inp ys (b::yTmp) xSave (none,some b)
           have h3:=hmissRestY inp (b::yTmp) ys (none,some b)
           have hr : (b::yTmp).reverse++ys=yTmp.reverse++(b::ys):=by simp
           rw [hr] at h3
           simp only [mN_,singleStk_nil] at h1
           exact eCh (eST hs (eAp h1 h2)) h3 (by simp;omega)
       | cons a as ih =>
         intro y yTmp xSave v hne
         have hinv : hf.outputAlphabet (hf.outputAlphabet.invFun a)=a:=hf.outputAlphabet.right_inv a
         cases y with
         | nil =>
           have hs : sC ⟨some (inl .cmpY),(v,qI0),
               cS (CS.mk inp [] [] yTmp xSave []).k_ (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun (a::as)))⟩ =
               some ⟨some (inl .missDrainF),((some a,none),qI0),
                 cS (CS.mk inp [] [] yTmp xSave []).k_ (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun as))⟩ := by
             simp only [sC,TM2.step,prog,stepAux,cS,singleStk_self,mC_,
               hC_,tC_,mS_,hinv,osI]
             rw [uCR,update_singleStk_self]
             simp only [cS,CS.k_,hN_,tN_,iN_]
             have hne1 : (some a == (none : Option Bool))=false:=rfl
             rw [hne1];simp only [cF_]
             congr 1;rw [uCI,CS.u2]
           have h1:=hmissDrainF inp [] yTmp xSave as (some a,none)
           have h2:=hmissDrainX inp [] yTmp xSave (none,none)
           have h3:=hmissRestY inp yTmp [] (none,none)
           exact eCh (eST hs (eAp h1 h2)) h3 (by simp;omega)
         | cons b bs =>
           by_cases hab : a=b
           · subst hab
             have hs : sC ⟨some (inl .cmpY),(v,qI0),
                 cS (CS.mk inp [] (a::bs) yTmp xSave []).k_ (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun (a::as)))⟩ =
                 some ⟨some (inl .cmpY),((some a,some a),qI0),
                   cS (CS.mk inp [] bs (a::yTmp) xSave []).k_ (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun as))⟩ := by
               simp only [sC,TM2.step,prog,stepAux,cS,singleStk_self,mC_,
                 hC_,tC_,mS_,hinv,osI]
               rw [uCR,update_singleStk_self]
               simp only [cS,CS.k_,hC_,tC_,bT_,
                 cT_,iS_,gD_]
               congr 1;rw [uCI,CS.u2,uCI,CS.u3];rfl
             have hne' : as ≠ bs:=fun h=>hne (by rw [h])
             have hrest:=ih bs (a::yTmp) xSave (some a,some a) hne'
             have hr : (a::yTmp).reverse++bs=yTmp.reverse++(a::bs):=by simp
             rw [hr] at hrest
             exact eMo (eST hs hrest) (by simp;omega)
           · have hs : sC ⟨some (inl .cmpY),(v,qI0),
                 cS (CS.mk inp [] (b::bs) yTmp xSave []).k_ (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun (a::as)))⟩ =
                 some ⟨some (inl .missDrainF),((some a,some b),qI0),
                   cS (CS.mk inp [] bs (b::yTmp) xSave []).k_ (sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun as))⟩ := by
               simp only [sC,TM2.step,prog,stepAux,cS,singleStk_self,mC_,
                 hC_,tC_,mS_,hinv,osI]
               rw [uCR,update_singleStk_self]
               simp only [cS,CS.k_,hC_,tC_,iS_,
                 gD_]
               have hne1 : (some a == some b)=false:=by cases a <;> cases b <;> simp_all
               rw [hne1];simp only [cF_,cT_]
               congr 1;rw [uCI,CS.u2,uCI,CS.u3];rfl
             have h1:=hmissDrainF inp bs (b::yTmp) xSave as (some a,some b)
             have h2:=hmissDrainX inp bs (b::yTmp) xSave (none,some b)
             have h3:=hmissRestY inp (b::yTmp) bs (none,some b)
             have hr : (b::yTmp).reverse++bs=yTmp.reverse++(b::bs):=by simp
             rw [hr] at h3
             exact eCh (eST hs (eAp h1 h2)) h3 (by simp;omega)
     have hrevY : ∀ (inp cur y : List Bool) (v : Option Bool × Option Bool),
         EvT sC
           ⟨some (inl .revY),(v,qI0),cS (CS.mk inp cur y [] [] []).k_ nSb⟩
           (some ⟨some (inl .readX),((none,v.2),qI0),cS (CS.mk inp [] (cur.reverse++y) [] [] []).k_ nSb⟩)
           (cur.length+1):=by
       intro inp cur;induction cur with
       | nil =>
         intro y v
         simpa using eSt (by simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,
           hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,CS.u1])
       | cons x xs ih =>
         intro y v
         have hs : sC ⟨some (inl .revY),(v,qI0),cS (CS.mk inp (x::xs) y [] [] []).k_ nSb⟩ =
             some ⟨some (inl .revY),((some x,v.2),qI0),cS (CS.mk inp xs (x::y) [] [] []).k_ nSb⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,
             tC_,iS_,cT_,gD_,osI]
           congr 1;rw [uCI,CS.u1,uCI,CS.u2];rfl
         have hr : (x::xs).reverse++y=xs.reverse++(x::y):=by simp
         rw [hr];exact eMo (eST hs (ih (x::y) (some x,v.2))) (by simp)
     have hrevX : ∀ (inp cur y acc : List Bool) (v : Option Bool × Option Bool),
         EvT sC
           ⟨some (inl .revX),(v,qI0),
             cS (CS.mk inp cur y [] acc []).k_ (sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun acc))⟩
           (some ⟨some (inr hf.tm.main),((none,none),qI0),
             cS (CS.mk inp [] y [] (cur.reverse++acc) []).k_
               (sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun (cur.reverse++acc)))⟩)
           (cur.length+1):=by
       intro inp cur;induction cur with
       | nil =>
         intro y acc v
         simpa using eSt (by simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,
           hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,CS.u1])
       | cons x xs ih =>
         intro y acc v
         have hs : sC ⟨some (inl .revX),(v,qI0),
             cS (CS.mk inp (x::xs) y [] acc []).k_ (sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun acc))⟩ =
             some ⟨some (inl .revX),((some x,v.2),qI0),
               cS (CS.mk inp xs y [] (x::acc) []).k_ (sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun (x::acc)))⟩ := by
           simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,
             tC_,iS_,cT_,gD_,osI]
           congr 1;rw [uCI,CS.u1,uCI,CS.u4,uCR]
           simp only [mC_,cS,CS.k_,singleStk_self,update_singleStk_self]
         have hr : (x::xs).reverse++acc=xs.reverse++(x::acc):=by simp
         rw [hr];exact eMo (eST hs (ih y (x::acc) (some x,v.2))) (by simp)
     have hreadYSome : ∀ (s acc blk rest : List Bool) (v : Option Bool × Option Bool),
         scB acc s=some (blk,rest) →
         EvT sC
           ⟨some (inl .readY),(v,qI0),cS (CS.mk s acc [] [] [] []).k_ nSb⟩
           (some ⟨some (inl .revY),((some false,v.2),qI0),cS (CS.mk rest blk.reverse [] [] [] []).k_ nSb⟩)
           (blk.length - acc.length+1):=by
       intro s;induction hn : s.length using Nat.strongRecOn generalizing s with
       | ind n ih =>
         intro acc blk rest v h;subst hn
         cases s with
         | nil=>simp [scB] at h
         | cons a t =>
           cases a with
           | false =>
             simp only [scB,osI,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩
             have hs : sC ⟨some (inl .readY),(v,qI0),cS (CS.mk (false::t) acc [] [] [] []).k_ nSb⟩ =
                 some ⟨some (inl .revY),((some false,v.2),qI0),cS (CS.mk t acc [] [] [] []).k_ nSb⟩ := by
               simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,tC_,osI]
               have hf1 : (some false == some true)=false:=rfl
               have hf2 : (some false == some false)=true:=rfl
               rw [hf1,hf2];simp only [cF_,cT_];congr 1;rw [uCI,CS.u0]
             simpa using eSt hs
           | true =>
             cases t with
             | nil=>simp [scB] at h
             | cons x rest' =>
               simp only [scB] at h;have ⟨_,hle⟩ := scBL h;simp only [lC_] at hle
               have hs : sC ⟨some (inl .readY),(v,qI0),cS (CS.mk (true::x::rest') acc [] [] [] []).k_ nSb⟩ =
                   some ⟨some (inl .readY),((some x,v.2),qI0),cS (CS.mk rest' (x::acc) [] [] [] []).k_ nSb⟩ := by
                 simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,tC_,bT_,cT_,osI]
                 rw [uCI,CS.u0]
                 simp only [cS,CS.k_,hC_,tC_,iS_,cT_,gD_]
                 congr 1;rw [uCI,CS.u0,uCI,CS.u1];rfl
               exact eMo (eST hs (ih rest'.length (by simp) rest' rfl (x::acc) blk rest (some x,v.2) h)) (by simp only [lC_];omega)
     have hreadYNone : ∀ (s acc : List Bool) (v : Option Bool × Option Bool),
         scB acc s=none →
         EvT sC
           ⟨some (inl .readY),(v,qI0),cS (CS.mk s acc [] [] [] []).k_ nSb⟩
           (some ⟨none,((none,none),qI0),cS (CS.mk [] [] [] [] [] []).k_ nSb⟩)
           (s.length+acc.length+4):=by
       intro s;induction hn : s.length using Nat.strongRecOn generalizing s with
       | ind n ih =>
         intro acc v h;subst hn
         cases s with
         | nil =>
           have hs : sC ⟨some (inl .readY),(v,qI0),cS (CS.mk [] acc [] [] [] []).k_ nSb⟩ =
               some ⟨some (inl .failDrainCur),((none,v.2),qI0),cS (CS.mk [] acc [] [] [] []).k_ nSb⟩ := by
             simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hN_,tN_,osI]
             have h1 : ((none : Option Bool) == some true)=false:=rfl
             have h2 : ((none : Option Bool) == some false)=false:=rfl
             rw [h1,h2];simp only [cF_];congr 1;rw [uCI,CS.u0]
           exact eMo (eST hs (hfailCur acc [] (none,v.2))) (by simp)
         | cons a t =>
           cases a with
           | false=>simp [scB] at h
           | true =>
             cases t with
             | nil =>
               have hs : sC ⟨some (inl .readY),(v,qI0),cS (CS.mk [true] acc [] [] [] []).k_ nSb⟩ =
                   some ⟨some (inl .failDrainCur),((none,v.2),qI0),cS (CS.mk [] acc [] [] [] []).k_ nSb⟩ := by
                 simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,tC_,bT_,cT_,osI]
                 rw [uCI,CS.u0]
                 simp only [cS,CS.k_,hN_,tN_,iN_,cF_]
                 rw [uCI,CS.u0]
               exact eMo (eST hs (hfailCur acc [] (none,v.2))) (by simp)
             | cons x rest' =>
               simp only [scB] at h
               have hs : sC ⟨some (inl .readY),(v,qI0),cS (CS.mk (true::x::rest') acc [] [] [] []).k_ nSb⟩ =
                   some ⟨some (inl .readY),((some x,v.2),qI0),cS (CS.mk rest' (x::acc) [] [] [] []).k_ nSb⟩ := by
                 simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,tC_,bT_,cT_,osI]
                 rw [uCI,CS.u0]
                 simp only [cS,CS.k_,hC_,tC_,iS_,cT_,gD_]
                 congr 1;rw [uCI,CS.u0,uCI,CS.u1];rfl
               exact eMo (eST hs (ih rest'.length (by simp) rest' rfl (x::acc) (some x,v.2) h)) (by simp only [lC_];omega)
     have hreadXSome : ∀ (s acc y blk rest : List Bool) (v : Option Bool × Option Bool),
         scB acc s=some (blk,rest) →
         EvT sC
           ⟨some (inl .readX),(v,qI0),cS (CS.mk s acc y [] [] []).k_ nSb⟩
           (some ⟨some (inl .revX),((some false,v.2),qI0),cS (CS.mk rest blk.reverse y [] [] []).k_ nSb⟩)
           (blk.length - acc.length+1):=by
       intro s;induction hn : s.length using Nat.strongRecOn generalizing s with
       | ind n ih =>
         intro acc y blk rest v h;subst hn
         cases s with
         | nil=>simp [scB] at h
         | cons a t =>
           cases a with
           | false =>
             simp only [scB,osI,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩
             have hs : sC ⟨some (inl .readX),(v,qI0),cS (CS.mk (false::t) acc y [] [] []).k_ nSb⟩ =
                 some ⟨some (inl .revX),((some false,v.2),qI0),cS (CS.mk t acc y [] [] []).k_ nSb⟩ := by
               simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,tC_,osI]
               have hf1 : (some false == some true)=false:=rfl
               have hf2 : (some false == some false)=true:=rfl
               rw [hf1,hf2];simp only [cF_,cT_];congr 1;rw [uCI,CS.u0]
             simpa using eSt hs
           | true =>
             cases t with
             | nil=>simp [scB] at h
             | cons x rest' =>
               simp only [scB] at h;have ⟨_,hle⟩ := scBL h;simp only [lC_] at hle
               have hs : sC ⟨some (inl .readX),(v,qI0),cS (CS.mk (true::x::rest') acc y [] [] []).k_ nSb⟩ =
                   some ⟨some (inl .readX),((some x,v.2),qI0),cS (CS.mk rest' (x::acc) y [] [] []).k_ nSb⟩ := by
                 simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,tC_,bT_,cT_,osI]
                 rw [uCI,CS.u0]
                 simp only [cS,CS.k_,hC_,tC_,iS_,cT_,gD_]
                 congr 1;rw [uCI,CS.u0,uCI,CS.u1];rfl
               exact eMo (eST hs (ih rest'.length (by simp) rest' rfl (x::acc) y blk rest (some x,v.2) h)) (by simp only [lC_];omega)
     have hreadXNone : ∀ (s acc y : List Bool) (v : Option Bool × Option Bool),
         scB acc s=none →
         EvT sC
           ⟨some (inl .readX),(v,qI0),cS (CS.mk s acc y [] [] []).k_ nSb⟩
           (some ⟨none,((none,none),qI0),cS (CS.mk [] [] [] [] [] []).k_ nSb⟩)
           (s.length+acc.length+y.length+4):=by
       intro s;induction hn : s.length using Nat.strongRecOn generalizing s with
       | ind n ih =>
         intro acc y v h;subst hn
         cases s with
         | nil =>
           have hs : sC ⟨some (inl .readX),(v,qI0),cS (CS.mk [] acc y [] [] []).k_ nSb⟩ =
               some ⟨some (inl .failDrainCur),((none,v.2),qI0),cS (CS.mk [] acc y [] [] []).k_ nSb⟩ := by
             simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hN_,tN_,osI]
             have h1 : ((none : Option Bool) == some true)=false:=rfl
             have h2 : ((none : Option Bool) == some false)=false:=rfl
             rw [h1,h2];simp only [cF_];congr 1;rw [uCI,CS.u0]
           exact eMo (eST hs (hfailCur acc y (none,v.2))) (by simp)
         | cons a t =>
           cases a with
           | false=>simp [scB] at h
           | true =>
             cases t with
             | nil =>
               have hs : sC ⟨some (inl .readX),(v,qI0),cS (CS.mk [true] acc y [] [] []).k_ nSb⟩ =
                   some ⟨some (inl .failDrainCur),((none,v.2),qI0),cS (CS.mk [] acc y [] [] []).k_ nSb⟩ := by
                 simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,tC_,bT_,cT_,osI]
                 rw [uCI,CS.u0]
                 simp only [cS,CS.k_,hN_,tN_,iN_,cF_]
                 rw [uCI,CS.u0]
               exact eMo (eST hs (hfailCur acc y (none,v.2))) (by simp)
             | cons x rest' =>
               simp only [scB] at h
               have hs : sC ⟨some (inl .readX),(v,qI0),cS (CS.mk (true::x::rest') acc y [] [] []).k_ nSb⟩ =
                   some ⟨some (inl .readX),((some x,v.2),qI0),cS (CS.mk rest' (x::acc) y [] [] []).k_ nSb⟩ := by
                 simp only [sC,TM2.step,prog,stepAux,cS,CS.k_,hC_,tC_,bT_,cT_,osI]
                 rw [uCI,CS.u0]
                 simp only [cS,CS.k_,hC_,tC_,iS_,cT_,gD_]
                 congr 1;rw [uCI,CS.u0,uCI,CS.u1];rfl
               exact eMo (eST hs (ih rest'.length (by simp) rest' rfl (x::acc) y (some x,v.2) h)) (by simp only [lC_];omega)
     let Cper:=hf.time.eval s0.length+(oBP hf).eval s0.length+5 * s0.length+12
     have hloop : ∀ (s y : List Bool) (v : Option Bool × Option Bool),
         s.length ≤ s0.length → y.length ≤ s0.length →
         EvT sC
           ⟨some (inl .readX),(v,qI0),cS (CS.mk s [] y [] [] []).k_ nSb⟩
           (some ⟨none,((none,none),qI0),
             cS (CS.mk [] [] [] [] [] (invCheckLoop f y s.length s)).k_ nSb⟩)
           ((s.length+1) * Cper):=by
       intro s;induction hn : s.length using Nat.strongRecOn generalizing s with
       | ind n ih =>
         intro y v hs_le hy_le;subst hn
         cases hsc : scB [] s with
         | none =>
           have hres : invCheckLoop f y s.length s=[]:=by cases h : s.length <;> simp [invCheckLoop,hsc]
           rw [hres]
           have h1:=hreadXNone s [] y v hsc
           simp only [lN_,add_zero] at h1
           have hmul : Cper ≤ (s.length+1) * Cper:=Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
           exact eMo h1 (by dsimp [Cper] at *;omega)
         | some p =>
           rcases p with ⟨x,rest⟩
           have ⟨hlen,_⟩ := scBL hsc;simp only [lN_,nZ_] at hlen
           let m:=2 * x.length+rest.length
           have hm : s.length=m+1:=by omega
           have h1:=hreadXSome s [] y x rest v hsc
           simp only [lN_,nZ_] at h1
           have h2:=hrevX rest x.reverse y [] (some false,v.2)
           simp only [rR_,aN_,lR_,mN_,singleStk_nil] at h2
           have h3_sub : EvT (TM2.step hf.tm.m)
               ⟨some hf.tm.main,qI0,sSk hf.tm.k₀ (List.map hf.inputAlphabet.invFun x)⟩
               (some ⟨none,qI0,sSk hf.tm.k₁ (List.map hf.outputAlphabet.invFun (f x))⟩)
               (hf.time.eval x.length):=by
             have ho:=hf.outputsFun x;let st:=ho.steps
             have h : (flip bind hf.tm.step)^[st] (some (initList hf.tm (List.map hf.inputAlphabet.invFun x))) =
                 Option.map (haltList hf.tm) (some (List.map hf.outputAlphabet.invFun (f x))):=ho.evals_in_steps
             rw [iLS,mS_,hLS] at h
             exact ⟨⟨st,h⟩,ho.steps_le_m⟩
           have h3:=eLS prog hf.tm.m inr (inl .cmpY)
             (fun _=>rfl) (none,none) (CS.mk rest [] y [] x []).k_ h3_sub
           have hx_le : x.length ≤ s0.length:=by omega
           have ht_le : hf.time.eval x.length ≤ hf.time.eval s0.length:=poly_eval_mono hf.time hx_le
           have hout_le : (f x).length ≤ (oBP hf).eval s0.length :=
             (tOL hf x).trans (poly_eval_mono (oBP hf) (by dsimp [id];omega))
           by_cases hfx : f x=y
           · have hres : invCheckLoop f y s.length s=x:=by
               rw [hm,invCheckLoop,hsc];simp [hfx]
             rw [hres];rw [hfx] at h3
             have h4:=hcmpEq rest y [] x (none,none)
             simp only [aN_] at h4
             have h5:=hwinDrainInp rest [] y.reverse x (none,none)
             have h6:=hwinDrainY [] y.reverse x (none,none)
             have h7:=hwinDrainYTmp y.reverse x (none,none)
             have h8:=hwinRevX x [] (none,none)
             simp only [aN_] at h8
             have h9:=hwinOut x.reverse [] (none,none)
             simp only [rR_,aN_,lR_] at h9
             have hmul : Cper ≤ (s.length+1) * Cper:=Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
             exact eCh (eAp (eAp (eAp (eAp (eAp
               (eAp (eAp h1 h2) h3) h4) h5) h6) h7) h8) h9 (by simp only [lN_,lR_];dsimp [Cper] at *;omega)
           · have hres : invCheckLoop f y s.length s=invCheckLoop f y rest.length rest:=by
               rw [hm,invCheckLoop,hsc];dsimp only
               have hbeq : (f x == y)=false:=beq_false_of_ne hfx
               rw [hbeq];simp only [Bool.false_eq_true,↓reduceIte]
               exact invCheckLoop_eq_of_ge f y rest m rest.length (by omega) le_rfl
             rw [hres]
             have h4:=hcmpNe rest (f x) y [] x (none,none) hfx
             simp only [rN_,nA_,lN_,add_zero] at h4
             have h5:=ih rest.length (by omega) rest rfl y (none,none) (by omega) hy_le
             have hdist : (s.length+1) * Cper=(2 * x.length+1) * Cper+(rest.length+1) * Cper:=by
               rw [hlen];ring
             have hpos : 1 ≤ 2 * x.length+1:=by omega
             have hmul : Cper ≤ (2 * x.length+1) * Cper:=Nat.le_mul_of_pos_left _ hpos
             exact eCh (eAp (eAp (eAp h1 h2) h3) h4) h5 (by dsimp [Cper] at *;omega)
     have hT : Tpoly.eval s0.length=(s0.length+1) * Cper+10:=by
       simp only [Tpoly,Cper,eval_add,eval_mul,eval_X,eval_C]
     have hall : EvT sC
         ⟨some (inl .readY),((none,none),qI0),cS (CS.mk s0 [] [] [] [] []).k_ nSb⟩
         (some ⟨none,((none,none),qI0),cS (CS.mk [] [] [] [] [] (iCk_ f s0)).k_ nSb⟩)
         (Tpoly.eval s0.length):=by
       unfold iCk_
       cases hsc : scB [] s0 with
       | none =>
         have h1:=hreadYNone s0 [] (none,none) hsc
         simp only [lN_,add_zero] at h1
         have hmul : Cper ≤ (s0.length+1) * Cper:=Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
         exact eMo h1 (by rw [hT];dsimp [Cper] at *;omega)
       | some p =>
         rcases p with ⟨y,rest⟩
         have ⟨hlen,_⟩ := scBL hsc;simp only [lN_,nZ_] at hlen
         have h1:=hreadYSome s0 [] y rest (none,none) hsc
         simp only [lN_,nZ_] at h1
         have h2:=hrevY rest y.reverse [] (some false,none)
         simp only [rR_,aN_,lR_] at h2
         have h3:=hloop rest y (none,none) (by omega) (by omega)
         have hdist : (s0.length+1) * Cper=(2 * y.length+1) * Cper+(rest.length+1) * Cper:=by
           rw [hlen];ring
         have hpos : 1 ≤ 2 * y.length+1:=by omega
         have hmul : Cper ≤ (2 * y.length+1) * Cper:=Nat.le_mul_of_pos_left _ hpos
         exact eCh (eAp h1 h2) h3 (by rw [hT];dsimp [Cper] at *;omega)
     refine ⟨⟨hall.steps,?_⟩,hall.steps_le_m⟩
     have hinit : initList {
           K:=Fin 6 ⊕ hf.tm.K,k₀ := inl 0,k₁ := inl 5,
           Γ := sumΓ (fun _ : Fin 6=>Bool) hf.tm.Γ,Λ := CL_ ⊕ hf.tm.Λ,
           main:=inl .readY,σ := (Option Bool × Option Bool) × hf.tm.σ,
           initialState:=((none,none),qI0),m:=prog
         } (List.map (Equiv.refl Bool).invFun s0) =
         ⟨some (inl .readY),((none,none),qI0),
           cS (CS.mk s0 [] [] [] [] []).k_ nSb⟩ := by
       unfold initList;congr 1;funext k
       cases k with
       | inl i=>fin_cases i <;> simp [cS,CS.k_]
       | inr j=>simp [cS,nSb]
     have hhalt : Option.map (haltList {
           K:=Fin 6 ⊕ hf.tm.K,k₀ := inl 0,k₁ := inl 5,
           Γ := sumΓ (fun _ : Fin 6=>Bool) hf.tm.Γ,Λ := CL_ ⊕ hf.tm.Λ,
           main:=inl .readY,σ := (Option Bool × Option Bool) × hf.tm.σ,
           initialState:=((none,none),qI0),m:=prog
         }) (some (List.map (Equiv.refl Bool).invFun (iCk_ f s0))) =
         some ⟨none,((none,none),qI0),
           cS (CS.mk [] [] [] [] [] (iCk_ f s0)).k_ nSb⟩ := by
       simp only [mS_];congr 1;unfold haltList;congr 1;funext k
       cases k with
       | inl i=>fin_cases i <;> simp [cS,CS.k_]
       | inr j=>simp [cS,nSb]
     exact Eq.trans (congrArg (fun c=>(flip bind sC)^[hall.steps] (some c)) hinit)
       (Eq.trans hall.evals_in_steps hhalt.symm)
 }⟩
def tBk_ : ℕ → List Bool → Option (List (List Bool) × List Bool)
 | 0,s=>some ([],s)
 | m+1,s =>
  match scB [] s with
  | none=>none
  | some (b,rest) =>
   match tBk_ m rest with
   | none=>none
   | some (bs,rest')=>some (b::bs,rest')
lemma takeBlocks_length {m : ℕ} {s : List Bool} {bs : List (List Bool)} {rest : List Bool}
  (h : tBk_ m s=some (bs,rest)) :
  bs.length=m ∧ (encB bs).length+rest.length=s.length:=by
 induction m generalizing s bs rest with
 | zero =>
  simp only [tBk_,osI,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩;simp [encB]
 | succ m ih =>
  simp only [tBk_] at h
  cases hs : scB [] s with
  | none=>simp [hs] at h
  | some p =>
   rcases p with ⟨b,r1⟩
   simp only [hs] at h
   cases ht : tBk_ m r1 with
   | none=>simp [ht] at h
   | some q =>
    rcases q with ⟨bs',r2⟩
    simp only [ht,osI,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    have ⟨hl1,_⟩ := scBL hs;simp only [lN_,nZ_] at hl1
    have ⟨hbl,hlen⟩ := ih ht
    refine ⟨by simp [hbl],?_⟩
    simp only [encB,mC_,List.flatten_cons,lA_,lDl] at hlen ⊢
    omega
lemma takeBlocks_encodeBlocks (bs rest : List (List Bool)) :
  tBk_ bs.length (encB (bs++rest))=some (bs,encB rest):=by
 induction bs with
 | nil=>simp [tBk_]
 | cons b bs ih =>
  simp only [lC_,cA_,tBk_]
  have hsc : scB [] (encB (b::(bs++rest)))=some (b,encB (bs++rest)):=by
   simpa [encB] using scBD [] b (encB (bs++rest))
  rw [hsc];dsimp only;rw [ih]
def tPr_ : ℕ → List Bool → Option (List (ℕ × ℕ) × List Bool)
 | 0,s=>some ([],s)
 | m+1,s =>
  match scB [] s with
  | none=>none
  | some (bN,r1) =>
   match scB [] r1 with
   | none=>none
   | some (bCN,r2) =>
    match tPr_ m r2 with
    | none=>none
    | some (ps,r3)=>some ((bN.length,bCN.length)::ps,r3)
lemma takePairs_length {m : ℕ} {s : List Bool} {ps : List (ℕ × ℕ)} {rest : List Bool}
  (h : tPr_ m s=some (ps,rest)) :
  ps.length=m ∧ (encB (ps.flatMap fun p=>[rp p.1,rp p.2])).length+rest.length=s.length:=by
 induction m generalizing s ps rest with
 | zero =>
  simp only [tPr_,osI,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩;simp [encB]
 | succ m ih =>
  simp only [tPr_] at h
  cases hs1 : scB [] s with
  | none=>simp [hs1] at h
  | some p1 =>
   rcases p1 with ⟨bN,r1⟩;simp only [hs1] at h
   cases hs2 : scB [] r1 with
   | none=>simp [hs2] at h
   | some p2 =>
    rcases p2 with ⟨bCN,r2⟩;simp only [hs2] at h
    cases ht : tPr_ m r2 with
    | none=>simp [ht] at h
    | some q =>
     rcases q with ⟨ps',r3⟩;simp only [ht,osI,Prod.mk.injEq] at h
     rcases h with ⟨rfl,rfl⟩
     have ⟨hl1,_⟩ := scBL hs1;simp only [lN_,nZ_] at hl1
     have ⟨hl2,_⟩ := scBL hs2;simp only [lN_,nZ_] at hl2
     have ⟨hpl,hlen⟩ := ih ht
     refine ⟨by simp [hpl],?_⟩
     simp only [List.flatMap_cons,encB,mA_,List.flatten_append,
      mC_,mN_,List.flatten_cons,List.flatten_nil,lA_,
      lDl,lP_,lN_] at hlen ⊢
     omega
lemma takePairs_encodeBlocks (ps : List (ℕ × ℕ)) (rest : List (List Bool)) :
  tPr_ ps.length (encB ((ps.flatMap fun p=>[rp p.1,rp p.2])++rest)) =
   some (ps,encB rest):=by
 induction ps with
 | nil=>simp [tPr_]
 | cons p ps ih =>
  rcases p with ⟨n,cn⟩
  simp only [lC_,List.flatMap_cons,cA_,nA_,tPr_]
  have h1 : scB [] (encB (rp n::rp cn ::
    ((ps.flatMap fun p=>[rp p.1,rp p.2])++rest))) =
    some (rp n,encB (rp cn ::
    ((ps.flatMap fun p=>[rp p.1,rp p.2])++rest))):=by
   simpa [encB] using scBD [] (rp n) _
  have h2 : scB [] (encB (rp cn ::
    ((ps.flatMap fun p=>[rp p.1,rp p.2])++rest))) =
    some (rp cn,encB ((ps.flatMap fun p=>[rp p.1,rp p.2])++rest)):=by
   simpa [encB] using scBD [] (rp cn) _
  rw [h1];dsimp only;rw [h2];dsimp only;rw [ih];simp
def exB_ (ℓ : ℕ) (y : List Bool) (n cn : ℕ) (rg : List Bool) :
  ℕ → List (List Bool) → List (List Bool) → List Bool
 | _,_,[]=>[]
 | skip,befRev,yi::rest =>
  encB [rp skip,rp n,
   encB (befRev.reverse++y::rest),rg.take cn] ++
  exB_ ℓ y n cn rg (skip + ℓ) (yi::befRev) rest
lemma expandBlocks_eq_queries (ℓ : ℕ) (y : List Bool) (n cn : ℕ) (rg : List Bool) :
  ∀ (after bef : List (List Bool)) (i : ℕ),
   exB_ ℓ y n cn rg (i * ℓ) bef.reverse after =
    encB (((List.range after.length).map fun j =>
     ((i+j) * ℓ,n,encB (bef++after.set j y),rg.take cn)).flatMap fun q =>
      [rp q.1,rp q.2.1,q.2.2.1,q.2.2.2]):=by
 intro after;induction after with
 | nil=>intro bef i;simp [exB_,encB]
 | cons yi rest ih =>
  intro bef i
  simp only [exB_,rR_,lC_,List.range_succ_eq_map,
   mC_,List.flatMap_cons,Nat.add_zero,List.set_cons_zero]
  have h1:=ih (bef++[yi]) (i+1)
  rw [rA_,List.reverse_singleton,List.singleton_append] at h1
  have hadd : (i+1) * ℓ = i * ℓ + ℓ := by ring
  rw [hadd] at h1
  rw [h1]
  simp only [encB,mA_,List.flatten_append,List.map_map,List.flatMap_map]
  congr 1
  congr 1
  refine congrArg (List.map delimit) (List.flatMap_congr fun j _ => ?_)
  simp only [Function.comp_apply,List.set_cons_succ,aA_]
  have hidx : i+1+j=i+(j+1):=by omega
  rw [hidx];simp
def exP_ (ℓ : ℕ) (y : List Bool) (ys : List (List Bool)) (rg : List Bool) :
  List (ℕ × ℕ) → List Bool
 | []=>[]
 | (n,cn)::ps =>
  exB_ ℓ y n cn rg 0 [] ys++exP_ ℓ y ys rg ps
lemma expandPairs_eq_queries (ℓ : ℕ) (y : List Bool) (ys : List (List Bool)) (rg : List Bool)
  (ps : List (ℕ × ℕ)) :
  exP_ ℓ y ys rg ps =
   encB ((ps.flatMap fun p=>(List.range ys.length).map fun j =>
    (j * ℓ,p.1,encB (ys.set j y),rg.take p.2)).flatMap fun q =>
     [rp q.1,rp q.2.1,q.2.2.1,q.2.2.2]):=by
 induction ps with
 | nil=>rfl
 | cons p ps ih =>
  rcases p with ⟨n,cn⟩
  simp only [exP_,List.flatMap_cons,List.flatMap_append]
  have h1:=expandBlocks_eq_queries ℓ y n cn rg ys [] 0
  simp only [Nat.zero_mul,rN_,nA_,Nat.zero_add] at h1
  rw [h1,ih]
  simp [encB]
def iEL_ (ℓ t : ℕ) (y : List Bool) (ps : List (ℕ × ℕ)) :
  ℕ → List Bool → List Bool
 | 0,_=>[]
 | fuel+1,s =>
  match tBk_ t s with
  | none=>[]
  | some (ys,r1) =>
   match scB [] r1 with
   | none=>[]
   | some (rg,r2) =>
    exP_ ℓ y ys rg ps++iEL_ ℓ t y ps fuel r2
lemma invExpandLoop_eq_of_ge (ℓ t : ℕ) (y : List Bool) (ps : List (ℕ × ℕ)) :
  ∀ (s : List Bool) (f₁ f₂ : ℕ),s.length ≤ f₁ → s.length ≤ f₂ →
   iEL_ ℓ t y ps f₁ s=iEL_ ℓ t y ps f₂ s:=by
 intro s
 induction hn : s.length using Nat.strongRecOn generalizing s with
 | ind n ih =>
  intro f₁ f₂ h1 h2;subst hn
  cases ht : tBk_ t s with
  | none=>cases f₁ <;> cases f₂ <;> simp [iEL_,ht]
  | some p1 =>
   rcases p1 with ⟨ys,r1⟩
   have ⟨_,hl1⟩ := takeBlocks_length ht
   cases hs : scB [] r1 with
   | none=>cases f₁ <;> cases f₂ <;> simp [iEL_,ht,hs]
   | some p2 =>
    rcases p2 with ⟨rg,r2⟩
    have ⟨hl2,_⟩ := scBL hs;simp only [lN_,nZ_] at hl2
    cases f₁ with
    | zero=>omega
    | succ f₁' =>
     cases f₂ with
     | zero=>omega
     | succ f₂' =>
      simp only [iEL_,ht,hs];congr 1
      exact ih r2.length (by omega) r2 rfl f₁' f₂' (by omega) (by omega)
def iEx_ (s : List Bool) : List Bool :=
 match scB [] s with
 | none=>[]
 | some (bEll,r1) =>
  match scB [] r1 with
  | none=>[]
  | some (bT,r2) =>
   match scB [] r2 with
   | none=>[]
   | some (y,r3) =>
    match scB [] r3 with
    | none=>[]
    | some (bD,r4) =>
     match tPr_ bD.length r4 with
     | none=>[]
     | some (ps,r5) =>
      encB [rp bEll.length,y] ++
       iEL_ bEll.length bT.length y ps r5.length r5
lemma invExpandLoop_encodeBlocks (ℓ t : ℕ) (y : List Bool) (ps : List (ℕ × ℕ))
  (trials : List (List (List Bool) × List Bool))
  (ht : ∀ q ∈ trials,q.1.length=t) :
  let enc:=encB (trials.flatMap fun q=>q.1++[q.2])
  iEL_ ℓ t y ps enc.length enc =
   encB ((trials.flatMap fun tr=>ps.flatMap fun p=>(List.range tr.1.length).map fun j =>
    (j * ℓ,p.1,encB (tr.1.set j y),tr.2.take p.2)).flatMap fun q =>
     [rp q.1,rp q.2.1,q.2.2.1,q.2.2.2]):=by
 induction trials with
 | nil=>rfl
 | cons tr rest ih =>
  rcases tr with ⟨ys,rg⟩
  have hys : ys.length=t:=ht (ys,rg) (by simp)
  have hrest : ∀ q ∈ rest,q.1.length=t:=fun q hq=>ht q (by simp [hq])
  dsimp only
  let encRest:=encB (rest.flatMap fun q=>q.1++[q.2])
  let encAll:=encB (ys++rg::rest.flatMap fun q=>q.1++[q.2])
  have h1 : tBk_ t encAll=some (ys,encB (rg::rest.flatMap fun q=>q.1++[q.2])):=by
   rw [← hys];exact takeBlocks_encodeBlocks ys _
  have h2 : scB [] (encB (rg::rest.flatMap fun q=>q.1++[q.2]))=some (rg,encRest):=by
   simpa [encRest,encB] using scBD [] rg encRest
  have hlen : encAll.length=(encB ys).length+(2 * rg.length+1)+encRest.length:=by
   simp [encAll,encRest,encB];omega
  let m:=encAll.length - 1
  have hm : encAll.length=m+1:=by omega
  have hhead : encB (((ys,rg)::rest).flatMap fun q=>q.1++[q.2])=encAll:=by
   simp [encAll,List.flatMap_cons]
  rw [hhead,hm,iEL_,h1];dsimp only;rw [h2];dsimp only
  rw [invExpandLoop_eq_of_ge ℓ t y ps encRest m encRest.length (by omega) le_rfl,
   expandPairs_eq_queries,ih hrest]
  simp [encB,List.flatMap_cons,List.flatMap_append]
inductive EL_
 | scan | moveEll | moveT | startBuildY | buildYDel | moveD
 | hdrPairLoop | encPairN | encPairCN | revPairsHdr
 | emitHdrEll | restHdrEll | emitHdrY | restHdrY
 | startTrial | copyT | restT | trialReadYs | revYi | encYi | revYsHdr | revRG
 | pairLoop | readPairN | readPairCN | restPairsBuf | drainTrialYs | drainTrialRG
 | iLoop | popCurY | revCurY
 | emitSkip | restSkip | emitN | restN
 | revBefToTmp | emitBef | emitYDel | restYDel | emitAfter | restAfter
 | emitRG | restRG | restCN | pushCurToBef | addEllToSkip | restEllSkip
 | drainSkip | drainPairN | drainPairCN | revBefToAfter
 | drain (d : Fin 15) | revOut
deriving DecidableEq
def expLabelEquiv : EL_ ≃ Fin 15 ⊕ Fin 52 where
 toFun
   | .drain d=>inl d
   | .scan=>inr 0 | .moveEll=>inr 1 | .moveT=>inr 2 | .startBuildY=>inr 3
   | .buildYDel=>inr 4 | .moveD=>inr 5 | .hdrPairLoop=>inr 6 | .encPairN=>inr 7
   | .encPairCN=>inr 8 | .revPairsHdr=>inr 9 | .emitHdrEll=>inr 10 | .restHdrEll=>inr 11
   | .emitHdrY=>inr 12 | .restHdrY=>inr 13 | .startTrial=>inr 14 | .copyT=>inr 15
   | .restT=>inr 16 | .trialReadYs=>inr 17 | .revYi=>inr 18 | .encYi=>inr 19
   | .revYsHdr=>inr 20 | .revRG=>inr 21 | .pairLoop=>inr 22 | .readPairN=>inr 23
   | .readPairCN=>inr 24 | .restPairsBuf=>inr 25 | .drainTrialYs=>inr 26 | .drainTrialRG=>inr 27
   | .iLoop=>inr 28 | .popCurY=>inr 29 | .revCurY=>inr 30
   | .emitSkip=>inr 31 | .restSkip=>inr 32 | .emitN=>inr 33 | .restN=>inr 34
   | .revBefToTmp=>inr 35 | .emitBef=>inr 36 | .emitYDel=>inr 37 | .restYDel=>inr 38
   | .emitAfter=>inr 39 | .restAfter=>inr 40 | .emitRG=>inr 41 | .restRG=>inr 42
   | .restCN=>inr 43 | .pushCurToBef=>inr 44 | .addEllToSkip=>inr 45 | .restEllSkip=>inr 46
   | .drainSkip=>inr 47 | .drainPairN=>inr 48 | .drainPairCN=>inr 49 | .revBefToAfter=>inr 50
   | .revOut=>inr 51
 invFun
   | inl d => .drain d
   | inr x=>match x.val with
     | 0 => .scan | 1 => .moveEll | 2 => .moveT | 3 => .startBuildY
     | 4 => .buildYDel | 5 => .moveD | 6 => .hdrPairLoop | 7 => .encPairN
     | 8 => .encPairCN | 9 => .revPairsHdr | 10 => .emitHdrEll | 11 => .restHdrEll
     | 12 => .emitHdrY | 13 => .restHdrY | 14 => .startTrial | 15 => .copyT
     | 16 => .restT | 17 => .trialReadYs | 18 => .revYi | 19 => .encYi
     | 20 => .revYsHdr | 21 => .revRG | 22 => .pairLoop | 23 => .readPairN
     | 24 => .readPairCN | 25 => .restPairsBuf | 26 => .drainTrialYs | 27 => .drainTrialRG
     | 28 => .iLoop | 29 => .popCurY | 30 => .revCurY
     | 31 => .emitSkip | 32 => .restSkip | 33 => .emitN | 34 => .restN
     | 35 => .revBefToTmp | 36 => .emitBef | 37 => .emitYDel | 38 => .restYDel
     | 39 => .emitAfter | 40 => .restAfter | 41 => .emitRG | 42 => .restRG
     | 43 => .restCN | 44 => .pushCurToBef | 45 => .addEllToSkip | 46 => .restEllSkip
     | 47 => .drainSkip | 48 => .drainPairN | 49 => .drainPairCN | 50 => .revBefToAfter
     | _ => .revOut
 left_inv x:=by cases x <;> rfl
 right_inv x:=by
   rcases x with d | x
   · rfl
   · fin_cases x <;> rfl
instance : Fintype EL_:=Fintype.ofEquiv _ expLabelEquiv.symm
structure ES where
 inp : List Bool
 cR_ : List Bool
 eS_ : List Bool
 tS_ : List Bool
 yD_ : List Bool
 pB_ : List Bool
 pSv_ : List Bool
 yA_ : List Bool
 yB_ : List Bool
 curY : List Bool
 gS_ : List Bool
 nS_ : List Bool
 cN_ : List Bool
 skS_ : List Bool
 tmp : List Bool
 ctS_ : List Bool
 oR_ : List Bool
 out : List Bool
def ES.k_ (st : ES) (k : Fin 18) : List Bool :=
 match k.val with
 | 0=>st.inp | 1=>st.cR_ | 2=>st.eS_ | 3=>st.tS_
 | 4=>st.yD_ | 5=>st.pB_ | 6=>st.pSv_ | 7=>st.yA_
 | 8=>st.yB_ | 9=>st.curY | 10=>st.gS_ | 11=>st.nS_
 | 12=>st.cN_ | 13=>st.skS_ | 14=>st.tmp | 15=>st.ctS_
 | 16=>st.oR_ | _=>st.out
lemma ES.s0 (st : ES) : st.k_ 0=st.inp:=rfl
lemma ES.s1 (st : ES) : st.k_ 1=st.cR_:=rfl
lemma ES.s2 (st : ES) : st.k_ 2=st.eS_:=rfl
lemma ES.s3 (st : ES) : st.k_ 3=st.tS_:=rfl
lemma ES.s4 (st : ES) : st.k_ 4=st.yD_:=rfl
lemma ES.s5 (st : ES) : st.k_ 5=st.pB_:=rfl
lemma ES.s6 (st : ES) : st.k_ 6=st.pSv_:=rfl
lemma ES.s7 (st : ES) : st.k_ 7=st.yA_:=rfl
lemma ES.s8 (st : ES) : st.k_ 8=st.yB_:=rfl
lemma ES.s9 (st : ES) : st.k_ 9=st.curY:=rfl
lemma ES.s10 (st : ES) : st.k_ 10=st.gS_:=rfl
lemma ES.s11 (st : ES) : st.k_ 11=st.nS_:=rfl
lemma ES.s12 (st : ES) : st.k_ 12=st.cN_:=rfl
lemma ES.s13 (st : ES) : st.k_ 13=st.skS_:=rfl
lemma ES.s14 (st : ES) : st.k_ 14=st.tmp:=rfl
lemma ES.s15 (st : ES) : st.k_ 15=st.ctS_:=rfl
lemma ES.s16 (st : ES) : st.k_ 16=st.oR_:=rfl
lemma ES.s17 (st : ES) : st.k_ 17=st.out:=rfl
lemma ES.u0 (st : ES) (v : List Bool) : update st.k_ 0 v={ st with inp:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u1 (st : ES) (v : List Bool) : update st.k_ 1 v={ st with cR_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u2 (st : ES) (v : List Bool) : update st.k_ 2 v={ st with eS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u3 (st : ES) (v : List Bool) : update st.k_ 3 v={ st with tS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u4 (st : ES) (v : List Bool) : update st.k_ 4 v={ st with yD_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u5 (st : ES) (v : List Bool) : update st.k_ 5 v={ st with pB_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u6 (st : ES) (v : List Bool) : update st.k_ 6 v={ st with pSv_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u7 (st : ES) (v : List Bool) : update st.k_ 7 v={ st with yA_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u8 (st : ES) (v : List Bool) : update st.k_ 8 v={ st with yB_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u9 (st : ES) (v : List Bool) : update st.k_ 9 v={ st with curY:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u10 (st : ES) (v : List Bool) : update st.k_ 10 v={ st with gS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u11 (st : ES) (v : List Bool) : update st.k_ 11 v={ st with nS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u12 (st : ES) (v : List Bool) : update st.k_ 12 v={ st with cN_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u13 (st : ES) (v : List Bool) : update st.k_ 13 v={ st with skS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u14 (st : ES) (v : List Bool) : update st.k_ 14 v={ st with tmp:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u15 (st : ES) (v : List Bool) : update st.k_ 15 v={ st with ctS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u16 (st : ES) (v : List Bool) : update st.k_ 16 v={ st with oR_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma ES.u17 (st : ES) (v : List Bool) : update st.k_ 17 v={ st with out:=v }.k_:=by funext k;fin_cases k <;> rfl
abbrev ExpVar:=Fin 8 × Option Bool
def expAfterScan : Fin 8 → EL_
 | ⟨0,_⟩ => .moveEll
 | ⟨1,_⟩ => .moveT
 | ⟨2,_⟩ => .startBuildY
 | ⟨3,_⟩ => .moveD
 | ⟨4,_⟩ => .encPairN
 | ⟨5,_⟩ => .encPairCN
 | ⟨6,_⟩ => .revYi
 | ⟨7,_⟩ => .revRG
def eP : EL_ → TM2.Stmt (fun _ : Fin 18=>Bool) EL_ ExpVar
 | .scan =>
  pop 0 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2 == some true)
    (pop 0 (fun s o=>(s.1,o)) <|
     branch (fun s=>s.2.isSome)
      (push 1 (fun s=>s.2.getD false)<|goto (fun _ => .scan))
      (goto (fun _ => .drain 0)))
    (branch (fun s=>s.2 == some false)
     (goto (fun s=>expAfterScan s.1))
     (goto (fun _ => .drain 0)))
 | .moveEll =>
  pop 1 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 2 (fun _=>true)<|goto (fun _ => .moveEll))
    (load (fun _=>(1,none))<|goto (fun _ => .scan))
 | .moveT =>
  pop 1 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 3 (fun _=>true)<|goto (fun _ => .moveT))
    (load (fun _=>(2,none))<|goto (fun _ => .scan))
 | .startBuildY =>
  push 4 (fun _=>false)<|goto (fun _ => .buildYDel)
 | .buildYDel =>
  pop 1 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 4 (fun s=>s.2.getD false)<|push 4 (fun _=>true)<|goto (fun _ => .buildYDel))
    (load (fun _=>(3,none))<|goto (fun _ => .scan))
 | .moveD =>
  pop 1 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 15 (fun _=>true)<|goto (fun _ => .moveD))
    (goto (fun _ => .hdrPairLoop))
 | .hdrPairLoop =>
  pop 15 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (load (fun _=>(4,none))<|goto (fun _ => .scan))
    (goto (fun _ => .revPairsHdr))
 | .encPairN =>
  pop 1 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 6 (fun _=>true)<|push 6 (fun _=>true)<|goto (fun _ => .encPairN))
    (push 6 (fun _=>false)<|load (fun _=>(5,none))<|goto (fun _ => .scan))
 | .encPairCN =>
  pop 1 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 6 (fun _=>true)<|push 6 (fun _=>true)<|goto (fun _ => .encPairCN))
    (push 6 (fun _=>false)<|goto (fun _ => .hdrPairLoop))
 | .revPairsHdr =>
  pop 6 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 5 (fun s=>s.2.getD false)<|goto (fun _ => .revPairsHdr))
    (goto (fun _ => .emitHdrEll))
 | .emitHdrEll =>
  pop 2 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 14 (fun _=>true)<|push 16 (fun _=>true)<|push 16 (fun _=>true)<|goto (fun _ => .emitHdrEll))
    (push 16 (fun _=>false)<|goto (fun _ => .restHdrEll))
 | .restHdrEll =>
  pop 14 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 2 (fun _=>true)<|goto (fun _ => .restHdrEll))
    (goto (fun _ => .emitHdrY))
 | .emitHdrY =>
  pop 4 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 14 (fun s=>s.2.getD false)<|push 16 (fun s=>s.2.getD false)<|goto (fun _ => .emitHdrY))
    (goto (fun _ => .restHdrY))
 | .restHdrY =>
  pop 14 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 4 (fun s=>s.2.getD false)<|goto (fun _ => .restHdrY))
    (goto (fun _ => .startTrial))
 | .startTrial=>goto (fun _ => .copyT)
 | .copyT =>
  pop 3 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 14 (fun _=>true)<|push 15 (fun _=>true)<|goto (fun _ => .copyT))
    (goto (fun _ => .restT))
 | .restT =>
  pop 14 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 3 (fun _=>true)<|goto (fun _ => .restT))
    (goto (fun _ => .trialReadYs))
 | .trialReadYs =>
  pop 15 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (load (fun _=>(6,none))<|goto (fun _ => .scan))
    (goto (fun _ => .revYsHdr))
 | .revYi =>
  pop 1 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 14 (fun s=>s.2.getD false)<|goto (fun _ => .revYi))
    (goto (fun _ => .encYi))
 | .encYi =>
  pop 14 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 8 (fun _=>true)<|push 8 (fun s=>s.2.getD false)<|goto (fun _ => .encYi))
    (push 8 (fun _=>false)<|goto (fun _ => .trialReadYs))
 | .revYsHdr =>
  pop 8 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 7 (fun s=>s.2.getD false)<|goto (fun _ => .revYsHdr))
    (load (fun _=>(7,none))<|goto (fun _ => .scan))
 | .revRG =>
  pop 1 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 10 (fun s=>s.2.getD false)<|goto (fun _ => .revRG))
    (goto (fun _ => .pairLoop))
 | .pairLoop =>
  peek 5 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (goto (fun _ => .readPairN))
    (goto (fun _ => .restPairsBuf))
 | .readPairN =>
  pop 5 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2 == some true)
    (push 6 (fun _=>true)<|pop 5 (fun s o=>(s.1,o)) <|
     push 6 (fun s=>s.2.getD false)<|push 11 (fun _=>true)<|goto (fun _ => .readPairN))
    (push 6 (fun _=>false)<|goto (fun _ => .readPairCN))
 | .readPairCN =>
  pop 5 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2 == some true)
    (push 6 (fun _=>true)<|pop 5 (fun s o=>(s.1,o)) <|
     push 6 (fun s=>s.2.getD false)<|push 12 (fun _=>true)<|goto (fun _ => .readPairCN))
    (push 6 (fun _=>false)<|goto (fun _ => .iLoop))
 | .restPairsBuf =>
  pop 6 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 5 (fun s=>s.2.getD false)<|goto (fun _ => .restPairsBuf))
    (goto (fun _ => .drainTrialYs))
 | .drainTrialYs =>
  pop 7 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome) (goto (fun _ => .drainTrialYs)) (goto (fun _ => .drainTrialRG))
 | .drainTrialRG =>
  pop 10 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome) (goto (fun _ => .drainTrialRG)) (goto (fun _ => .startTrial))
 | .iLoop =>
  peek 7 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (goto (fun _ => .popCurY))
    (goto (fun _ => .drainSkip))
 | .popCurY =>
  pop 7 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2 == some true)
    (push 14 (fun _=>true)<|pop 7 (fun s o=>(s.1,o)) <|
     push 14 (fun s=>s.2.getD false)<|goto (fun _ => .popCurY))
    (push 14 (fun _=>false)<|goto (fun _ => .revCurY))
 | .revCurY =>
  pop 14 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 9 (fun s=>s.2.getD false)<|goto (fun _ => .revCurY))
    (goto (fun _ => .emitSkip))
 | .emitSkip =>
  pop 13 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 14 (fun _=>true)<|push 16 (fun _=>true)<|push 16 (fun _=>true)<|goto (fun _ => .emitSkip))
    (push 16 (fun _=>false)<|goto (fun _ => .restSkip))
 | .restSkip =>
  pop 14 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 13 (fun _=>true)<|goto (fun _ => .restSkip))
    (goto (fun _ => .emitN))
 | .emitN =>
  pop 11 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 14 (fun _=>true)<|push 16 (fun _=>true)<|push 16 (fun _=>true)<|goto (fun _ => .emitN))
    (push 16 (fun _=>false)<|goto (fun _ => .restN))
 | .restN =>
  pop 14 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 11 (fun _=>true)<|goto (fun _ => .restN))
    (goto (fun _ => .revBefToTmp))
 | .revBefToTmp =>
  pop 8 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 14 (fun s=>s.2.getD false)<|goto (fun _ => .revBefToTmp))
    (goto (fun _ => .emitBef))
 | .emitBef =>
  pop 14 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 8 (fun s=>s.2.getD false)<|push 16 (fun _=>true)<|push 16 (fun s=>s.2.getD false)<|goto (fun _ => .emitBef))
    (goto (fun _ => .emitYDel))
 | .emitYDel =>
  pop 4 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 14 (fun s=>s.2.getD false)<|push 16 (fun _=>true)<|push 16 (fun s=>s.2.getD false)<|goto (fun _ => .emitYDel))
    (goto (fun _ => .restYDel))
 | .restYDel =>
  pop 14 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 4 (fun s=>s.2.getD false)<|goto (fun _ => .restYDel))
    (goto (fun _ => .emitAfter))
 | .emitAfter =>
  pop 7 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 14 (fun s=>s.2.getD false)<|push 16 (fun _=>true)<|push 16 (fun s=>s.2.getD false)<|goto (fun _ => .emitAfter))
    (push 16 (fun _=>false)<|goto (fun _ => .restAfter))
 | .restAfter =>
  pop 14 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 7 (fun s=>s.2.getD false)<|goto (fun _ => .restAfter))
    (goto (fun _ => .emitRG))
 | .emitRG =>
  pop 12 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 15 (fun _=>true) <|
     pop 10 (fun s o=>(s.1,o)) <|
      branch (fun s=>s.2.isSome)
       (push 14 (fun s=>s.2.getD false)<|push 16 (fun _=>true)<|push 16 (fun s=>s.2.getD false)<|goto (fun _ => .emitRG))
       (push 16 (fun _=>false)<|goto (fun _ => .restRG)))
    (push 16 (fun _=>false)<|goto (fun _ => .restRG))
 | .restRG =>
  pop 14 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 10 (fun s=>s.2.getD false)<|goto (fun _ => .restRG))
    (goto (fun _ => .restCN))
 | .restCN =>
  pop 15 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 12 (fun _=>true)<|goto (fun _ => .restCN))
    (goto (fun _ => .pushCurToBef))
 | .pushCurToBef =>
  pop 9 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 8 (fun s=>s.2.getD false)<|goto (fun _ => .pushCurToBef))
    (goto (fun _ => .addEllToSkip))
 | .addEllToSkip =>
  pop 2 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 14 (fun _=>true)<|push 13 (fun _=>true)<|goto (fun _ => .addEllToSkip))
    (goto (fun _ => .restEllSkip))
 | .restEllSkip =>
  pop 14 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 2 (fun _=>true)<|goto (fun _ => .restEllSkip))
    (goto (fun _ => .iLoop))
 | .drainSkip =>
  pop 13 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome) (goto (fun _ => .drainSkip)) (goto (fun _ => .drainPairN))
 | .drainPairN =>
  pop 11 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome) (goto (fun _ => .drainPairN)) (goto (fun _ => .drainPairCN))
 | .drainPairCN =>
  pop 12 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome) (goto (fun _ => .drainPairCN)) (goto (fun _ => .revBefToAfter))
 | .revBefToAfter =>
  pop 8 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 7 (fun s=>s.2.getD false)<|goto (fun _ => .revBefToAfter))
    (goto (fun _ => .pairLoop))
 | .drain d =>
  pop ⟨d.val+1,by omega⟩ (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (goto (fun _ => .drain d))
    (if h : d.val+1 < 15 then goto (fun _ => .drain ⟨d.val+1,h⟩) else goto (fun _ => .revOut))
 | .revOut =>
  pop 16 (fun s o=>(s.1,o)) <|
   branch (fun s=>s.2.isSome)
    (push 17 (fun s=>s.2.getD false)<|goto (fun _ => .revOut))
    (load (fun _=>(0,none)) halt)
def delBody (w : List Bool) : List Bool:=w.flatMap fun b=>[true,b]
lemma delimit_eq_delBody (w : List Bool) : delimit w=delBody w++[false]:=by
 induction w with
 | nil=>rfl
 | cons b l ih=>simp [delimit,delBody,ih]
lemma delBody_append (w₁ w₂ : List Bool) : delBody (w₁ ++ w₂)=delBody w₁ ++ delBody w₂ :=
 List.flatMap_append
lemma delBody_reverse_cons (b : Bool) (l : List Bool) :
  (delBody (b::l)).reverse=(delBody l).reverse++[b,true]:=by
 simp [delBody]
lemma length_delBody (w : List Bool) : (delBody w).length=2 * w.length:=by
 induction w with
 | nil=>rfl
 | cons b l ih=>simp [delBody] at ih ⊢;omega
lemma encodeBlocks_nil : encB []=[]:=rfl
lemma encodeBlocks_cons (b : List Bool) (bs : List (List Bool)) :
  encB (b::bs)=delimit b++encB bs:=rfl
lemma encodeBlocks_append (bs₁ bs₂ : List (List Bool)) :
  encB (bs₁ ++ bs₂)=encB bs₁ ++ encB bs₂ := by
 simp [encB]
abbrev sE:=TM2.step eP
def dC_ (stk : Fin 18 → List Bool) : ℕ → ℕ
 | 0=>(stk 15).length+1
 | r+1=>(stk ⟨15 - (r+1),by omega⟩).length+1+dC_ stk r
lemma drainCost_update_lt (stk : Fin 18 → List Bool) (k : Fin 18) (v : List Bool) :
  ∀ r,k.val < 15 - r → dC_ (update stk k v) r=dC_ stk r
 | 0,hk=>by
  simp only [dC_]
  have hne : (15 : Fin 18) ≠ k:=by intro h;subst h;omega
  simp [Function.update_of_ne hne]
 | r+1,hk=>by
  simp only [dC_]
  have hne : (⟨15 - (r+1),by omega⟩ : Fin 18) ≠ k:=by
   intro h;have:=congrArg Fin.val h;dsimp at this;omega
  rw [Function.update_of_ne hne,drainCost_update_lt stk k v r (by omega)]
lemma drainCost_eq (st : ES) :
  dC_ st.k_ 14 =
   st.cR_.length+st.eS_.length+st.tS_.length+st.yD_.length +
   st.pB_.length+st.pSv_.length+st.yA_.length+st.yB_.length +
   st.curY.length+st.gS_.length+st.nS_.length+st.cN_.length +
   st.skS_.length+st.tmp.length+st.ctS_.length+15:=by
 change (st.k_ 1).length+1+((st.k_ 2).length+1+((st.k_ 3).length+1 +
  ((st.k_ 4).length+1+((st.k_ 5).length+1+((st.k_ 6).length+1 +
  ((st.k_ 7).length+1+((st.k_ 8).length+1+((st.k_ 9).length+1 +
  ((st.k_ 10).length+1+((st.k_ 11).length+1+((st.k_ 12).length+1 +
  ((st.k_ 13).length+1+((st.k_ 14).length+1+((st.k_ 15).length+1))))))))))))))=_
 simp only [ES.s1,ES.s2,ES.s3,ES.s4,ES.s5,ES.s6,ES.s7,
  ES.s8,ES.s9,ES.s10,ES.s11,ES.s12,ES.s13,ES.s14,ES.s15]
 omega
def hdrainOne (d : Fin 15) :
   ∀ (xs : List Bool) (stk : Fin 18 → List Bool) (v : ExpVar),
     stk ⟨d.val+1,by omega⟩ = xs →
     EvT sE
       ⟨some (.drain d),v,stk⟩
       (some ⟨some (if h : d.val+1 < 15 then .drain ⟨d.val+1,h⟩ else .revOut),
         (v.1,none),update stk ⟨d.val+1,by omega⟩ []⟩)
       (xs.length+1)
 | [],stk,v,hstk=>by
   have hs : sE ⟨some (.drain d),v,stk⟩ =
       some ⟨some (if h : d.val+1 < 15 then .drain ⟨d.val+1,h⟩ else .revOut),
         (v.1,none),update stk ⟨d.val+1,by omega⟩ []⟩ := by
     by_cases hlt : d.val+1 < 15
     · simp [sE,TM2.step,eP,stepAux,hstk,hlt]
     · simp [sE,TM2.step,eP,stepAux,hstk,hlt]
   simpa using eSt hs
 | b::rest,stk,v,hstk=>by
   have hs : sE ⟨some (.drain d),v,stk⟩ =
       some ⟨some (.drain d),(v.1,some b),update stk ⟨d.val+1,by omega⟩ rest⟩ := by
     simp [sE,TM2.step,eP,stepAux,hstk]
   have hrec:=hdrainOne d rest (update stk ⟨d.val+1,by omega⟩ rest) (v.1,some b) (by simp)
   rw [Function.update_idem] at hrec
   exact eMo (eST hs hrec) (by simp)
lemma hdrainFrom :
   ∀ (rem : ℕ) (hrem : rem ≤ 14) (stk : Fin 18 → List Bool) (v : ExpVar),
     (∀ k : Fin 18,k.val < 15 - rem → stk k=[]) →
     stk 17=[] →
     ∃ v',Nonempty (EvT sE
       ⟨some (.drain ⟨14 - rem,by omega⟩),v,stk⟩
       (some ⟨some .revOut,v',(ES.mk [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] (stk 16) []).k_⟩)
       (dC_ stk rem))
 | 0,_,stk,v,hzero,h17=>by
   have h1:=hdrainOne ⟨14,by omega⟩ (stk 15) stk v rfl
   have heq : update stk ⟨14+1,by omega⟩ [] =
       (ES.mk [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] (stk 16) []).k_:=by
     have hk15 : (⟨14+1,by omega⟩ : Fin 18)=15:=rfl
     rw [hk15]
     funext k
     by_cases h15 : k=15
     · subst h15;simp [ES.s15]
     · rw [Function.update_of_ne h15]
       by_cases h16 : k=16
       · subst h16;rfl
       · by_cases h17k : k=17
         · subst h17k;simp [h17,ES.s17]
         · have hlt : k.val < 15 - 0:=by omega
           have hz:=hzero k hlt
           rw [hz];fin_cases k <;> first | rfl | (dsimp at hlt;omega)
   simp only [show ¬(14+1 < 15) by omega,↓reduceDIte] at h1
   rw [heq] at h1
   exact ⟨(v.1,none),⟨h1⟩⟩
 | rem+1,hrem,stk,v,hzero,h17=>by
   let d : Fin 15:=⟨14 - (rem+1),by omega⟩
   let k : Fin 18:=⟨d.val+1,by omega⟩
   have h1:=hdrainOne d (stk k) stk v rfl
   have hlt : d.val+1 < 15:=by dsimp [d];omega
   simp only [hlt,↓reduceDIte] at h1
   have hdnext : (⟨d.val+1,hlt⟩ : Fin 15)=⟨14 - rem,by omega⟩ := by ext;dsimp [d];omega
   rw [hdnext] at h1
   have hzero' : ∀ j : Fin 18,j.val < 15 - rem → update stk k [] j=[]:=by
     intro j hj
     by_cases hjk : j=k
     · subst hjk;simp
     · rw [Function.update_of_ne hjk]
       exact hzero j (by have : j.val ≠ k.val:=fun h=>hjk (Fin.ext h);dsimp [k,d] at this;omega)
   have h17' : update stk k [] 17=[]:=by
     rw [Function.update_of_ne (by intro h;have:=congrArg Fin.val h;dsimp [k,d] at this;omega)];exact h17
   have h16' : update stk k [] 16=stk 16:=by
     rw [Function.update_of_ne (by intro h;have:=congrArg Fin.val h;dsimp [k,d] at this;omega)]
   obtain ⟨v',⟨h2⟩⟩ := hdrainFrom rem (by omega) (update stk k []) (v.1,none) hzero' h17'
   rw [h16',drainCost_update_lt stk k [] rem (by dsimp [k,d];omega)] at h2
   have hkeq : k=⟨15 - (rem+1),by omega⟩ := by ext;dsimp [k,d];omega
   refine ⟨v',⟨eCh h1 h2 ?_⟩⟩
   simp only [dC_,hkeq];omega
def hrevOut :
  ∀ (acc out : List Bool) (st : ES) (v : ExpVar),
   EvT sE
    ⟨some .revOut,v,{ st with oR_:=acc,out:=out }.k_⟩
    (some ⟨none,(0,none),{ st with oR_:=[],out:=acc.reverse++out }.k_⟩)
    (acc.length+1)
 | [],out,st,v=>by
  simpa using eSt (by
   simp only [sE,TM2.step,eP,stepAux,ES.s16,
    hN_,tN_,iN_,cF_,osI]
   congr 1;rw [ES.u16])
 | b::rest,out,st,v=>by
  have hs : sE ⟨some .revOut,v,{ st with oR_:=b::rest,out:=out }.k_⟩ =
    some ⟨some .revOut,(v.1,some b),{ st with oR_:=rest,out:=b::out }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s16,
    hC_,tC_,iS_,gD_,cT_,osI]
   congr 1;rw [ES.u16,ES.s17,ES.u17]
  have hr : (b::rest).reverse++out=rest.reverse++(b::out):=by simp
  rw [hr]
  exact eMo (eST hs (hrevOut rest (b::out) st (v.1,some b))) (by simp)
lemma hdrainHalt (st : ES) (v : ExpVar) (h0 : st.inp=[]) (h17 : st.out=[]) :
  Nonempty (EvT sE
   ⟨some (.drain 0),v,st.k_⟩
   (some ⟨none,(0,none),(ES.mk [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] st.oR_.reverse).k_⟩)
   (dC_ st.k_ 14+st.oR_.length+1)):=by
 have hzero : ∀ k : Fin 18,k.val < 15 - 14 → st.k_ k=[]:=by
  intro k hk;have hk0 : k=0:=by ext;omega
  subst hk0;exact h0
 obtain ⟨v',⟨h1⟩⟩ := hdrainFrom 14 le_rfl st.k_ v hzero h17
 have h2:=hrevOut st.oR_ [] (ES.mk [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] []) v'
 simp only [aN_] at h2
 exact ⟨eCh h1 h2 (by omega)⟩
noncomputable def hscanSome :
  ∀ (s acc blk rest : List Bool) (st : ES) (m : Fin 8) (o : Option Bool),
   scB acc s=some (blk,rest) →
   EvT sE
    ⟨some .scan,(m,o),{ st with inp:=s,cR_:=acc }.k_⟩
    (some ⟨some (expAfterScan m),(m,some false),{ st with inp:=rest,cR_:=blk.reverse }.k_⟩)
    (blk.length - acc.length+1):=by
 intro s
 induction hn : s.length using Nat.strongRecOn generalizing s with
 | ind n ih =>
  intro acc blk rest st m o hsc;subst hn
  cases s with
  | nil=>simp [scB] at hsc
  | cons a t =>
   cases a with
   | false =>
    simp only [scB,osI,Prod.mk.injEq] at hsc
    rcases hsc with ⟨rfl,rfl⟩
    have hs : sE ⟨some .scan,(m,o),{ st with inp:=false::t,cR_:=acc }.k_⟩ =
      some ⟨some (expAfterScan m),(m,some false),{ st with inp:=t,cR_:=acc }.k_⟩ := by
     simp only [sE,TM2.step,eP,stepAux,ES.s0,
      hC_,tC_,ES.u0]
     rfl
    simpa [rR_] using eSt hs
   | true =>
    cases t with
    | nil=>simp [scB] at hsc
    | cons b rest' =>
     simp only [scB] at hsc
     have hs : sE ⟨some .scan,(m,o),{ st with inp:=true::b::rest',cR_:=acc }.k_⟩ =
       some ⟨some .scan,(m,some b),{ st with inp:=rest',cR_:=b::acc }.k_⟩ := by
      simp only [sE,TM2.step,eP,stepAux,ES.s0,
       hC_,tC_,bT_,cT_,ES.u0,
       iS_,gD_,ES.s1,ES.u1]
     have ⟨_,hle⟩ := scBL hsc
     simp only [lC_] at hle
     have hrec:=ih rest'.length (by simp) rest' rfl (b::acc) blk rest st m (some b) hsc
     exact eMo (eST hs hrec) (by simp only [lC_];omega)
lemma hscanNone :
  ∀ (s acc : List Bool) (st : ES) (m : Fin 8) (o : Option Bool),
   scB acc s=none →
   ∃ acc' : List Bool,acc'.length ≤ acc.length+s.length ∧
    Nonempty (EvT sE
     ⟨some .scan,(m,o),{ st with inp:=s,cR_:=acc }.k_⟩
     (some ⟨some (.drain 0),(m,none),{ st with inp:=[],cR_:=acc' }.k_⟩)
     (s.length+1)):=by
 intro s
 induction hn : s.length using Nat.strongRecOn generalizing s with
 | ind n ih =>
  intro acc st m o hsc;subst hn
  cases s with
  | nil =>
   refine ⟨acc,by simp,⟨eSt ?_⟩⟩
   simp only [sE,TM2.step,eP,stepAux,ES.s0,
    hN_,tN_,ES.u0,osI]
   rfl
  | cons a t =>
   cases a with
   | false=>simp [scB] at hsc
   | true =>
    cases t with
    | nil =>
     refine ⟨acc,by simp,⟨eMo (eSt ?_) (by simp)⟩⟩
     simp only [sE,TM2.step,eP,stepAux,ES.s0,
      hC_,tC_,bT_,cT_,ES.u0,
      hN_,tN_,iN_,cF_]
    | cons b rest' =>
     simp only [scB] at hsc
     have hs : sE ⟨some .scan,(m,o),{ st with inp:=true::b::rest',cR_:=acc }.k_⟩ =
       some ⟨some .scan,(m,some b),{ st with inp:=rest',cR_:=b::acc }.k_⟩ := by
      simp only [sE,TM2.step,eP,stepAux,ES.s0,
       hC_,tC_,bT_,cT_,ES.u0,
       iS_,gD_,ES.s1,ES.u1]
     obtain ⟨acc',hlen,⟨hrec⟩⟩ := ih rest'.length (by simp) rest' rfl (b::acc) st m (some b) hsc
     refine ⟨acc',by simp only [lC_] at hlen ⊢;omega,
      ⟨eMo (eST hs hrec) (by simp only [lC_];omega)⟩⟩
def hmoveEll : ∀ (xs : List Bool) (k : ℕ) (st : ES) (v : ExpVar),
  EvT sE ⟨some .moveEll,v,{ st with cR_:=xs,eS_:=rp k }.k_⟩
   (some ⟨some .scan,(1,none),{ st with cR_:=[],eS_:=rp (xs.length+k) }.k_⟩)
   (xs.length+1)
 | [],k,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s1,hN_,tN_,iN_,cF_,ES.u1])
 | b::xs,k,st,v=>by
  have hs : sE ⟨some .moveEll,v,{ st with cR_:=b::xs,eS_:=rp k }.k_⟩ =
    some ⟨some .moveEll,(v.1,some b),{ st with cR_:=xs,eS_:=rp (k+1) }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s1,hC_,tC_,iS_,cT_,ES.u1,ES.s2,ES.u2,rS_]
  have hadd : (b::xs).length+k=xs.length+(k+1):=by simp;omega
  rw [hadd];exact eMo (eST hs (hmoveEll xs (k+1) st (v.1,some b))) (by simp)
def hmoveT : ∀ (xs : List Bool) (k : ℕ) (st : ES) (v : ExpVar),
  EvT sE ⟨some .moveT,v,{ st with cR_:=xs,tS_:=rp k }.k_⟩
   (some ⟨some .scan,(2,none),{ st with cR_:=[],tS_:=rp (xs.length+k) }.k_⟩)
   (xs.length+1)
 | [],k,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s1,hN_,tN_,iN_,cF_,ES.u1])
 | b::xs,k,st,v=>by
  have hs : sE ⟨some .moveT,v,{ st with cR_:=b::xs,tS_:=rp k }.k_⟩ =
    some ⟨some .moveT,(v.1,some b),{ st with cR_:=xs,tS_:=rp (k+1) }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s1,hC_,tC_,iS_,cT_,ES.u1,ES.s3,ES.u3,rS_]
  have hadd : (b::xs).length+k=xs.length+(k+1):=by simp;omega
  rw [hadd];exact eMo (eST hs (hmoveT xs (k+1) st (v.1,some b))) (by simp)
def hbuildYDel : ∀ (xs acc : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .buildYDel,v,{ st with cR_:=xs,yD_:=acc }.k_⟩
   (some ⟨some .scan,(3,none),{ st with cR_:=[],yD_:=delBody xs.reverse++acc }.k_⟩)
   (xs.length+1)
 | [],acc,st,v=>by
  simpa [delBody] using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s1,hN_,tN_,iN_,cF_,ES.u1])
 | b::xs,acc,st,v=>by
  have hs : sE ⟨some .buildYDel,v,{ st with cR_:=b::xs,yD_:=acc }.k_⟩ =
    some ⟨some .buildYDel,(v.1,some b),{ st with cR_:=xs,yD_:=true::b::acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s1,hC_,tC_,iS_,gD_,cT_,ES.u1,ES.s4,ES.u4]
  have heq : delBody (b::xs).reverse++acc=delBody xs.reverse++(true::b::acc):=by
   simp [delBody]
  rw [heq];exact eMo (eST hs (hbuildYDel xs (true::b::acc) st (v.1,some b))) (by simp)
def hmoveD : ∀ (xs : List Bool) (k : ℕ) (st : ES) (v : ExpVar),
  EvT sE ⟨some .moveD,v,{ st with cR_:=xs,ctS_:=rp k }.k_⟩
   (some ⟨some .hdrPairLoop,(v.1,none),{ st with cR_:=[],ctS_:=rp (xs.length+k) }.k_⟩)
   (xs.length+1)
 | [],k,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s1,hN_,tN_,iN_,cF_,ES.u1])
 | b::xs,k,st,v=>by
  have hs : sE ⟨some .moveD,v,{ st with cR_:=b::xs,ctS_:=rp k }.k_⟩ =
    some ⟨some .moveD,(v.1,some b),{ st with cR_:=xs,ctS_:=rp (k+1) }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s1,hC_,tC_,iS_,cT_,ES.u1,ES.s15,ES.u15,rS_]
  have hadd : (b::xs).length+k=xs.length+(k+1):=by simp;omega
  rw [hadd];exact eMo (eST hs (hmoveD xs (k+1) st (v.1,some b))) (by simp)
def hencPairN : ∀ (xs acc : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .encPairN,v,{ st with cR_:=xs,pSv_:=acc }.k_⟩
   (some ⟨some .scan,(5,none),{ st with cR_:=[],pSv_:=(delimit (rp xs.length)).reverse++acc }.k_⟩)
   (xs.length+1)
 | [],acc,st,v=>by
  simpa [delimit] using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s1,hN_,tN_,iN_,cF_,ES.u1,ES.s6,ES.u6])
 | b::xs,acc,st,v=>by
  have hs : sE ⟨some .encPairN,v,{ st with cR_:=b::xs,pSv_:=acc }.k_⟩ =
    some ⟨some .encPairN,(v.1,some b),{ st with cR_:=xs,pSv_:=true::true::acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s1,hC_,tC_,iS_,cT_,ES.u1,ES.s6,ES.u6]
  rw [lC_,dRT]
  exact eMo (eST hs (hencPairN xs (true::true::acc) st (v.1,some b))) (by simp)
def hencPairCN : ∀ (xs acc : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .encPairCN,v,{ st with cR_:=xs,pSv_:=acc }.k_⟩
   (some ⟨some .hdrPairLoop,(v.1,none),{ st with cR_:=[],pSv_:=(delimit (rp xs.length)).reverse++acc }.k_⟩)
   (xs.length+1)
 | [],acc,st,v=>by
  simpa [delimit] using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s1,hN_,tN_,iN_,cF_,ES.u1,ES.s6,ES.u6])
 | b::xs,acc,st,v=>by
  have hs : sE ⟨some .encPairCN,v,{ st with cR_:=b::xs,pSv_:=acc }.k_⟩ =
    some ⟨some .encPairCN,(v.1,some b),{ st with cR_:=xs,pSv_:=true::true::acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s1,hC_,tC_,iS_,cT_,ES.u1,ES.s6,ES.u6]
  rw [lC_,dRT]
  exact eMo (eST hs (hencPairCN xs (true::true::acc) st (v.1,some b))) (by simp)
def hrevPairsHdr : ∀ (a b : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .revPairsHdr,v,{ st with pSv_:=a,pB_:=b }.k_⟩
   (some ⟨some .emitHdrEll,(v.1,none),{ st with pSv_:=[],pB_:=a.reverse++b }.k_⟩)
   (a.length+1)
 | [],b,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s6,hN_,tN_,iN_,cF_,ES.u6])
 | x::a,b,st,v=>by
  have hs : sE ⟨some .revPairsHdr,v,{ st with pSv_:=x::a,pB_:=b }.k_⟩ =
    some ⟨some .revPairsHdr,(v.1,some x),{ st with pSv_:=a,pB_:=x::b }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s6,hC_,tC_,iS_,gD_,cT_,ES.u6,ES.s5,ES.u5]
  have hr : (x::a).reverse++b=a.reverse++(x::b):=by simp
  rw [hr];exact eMo (eST hs (hrevPairsHdr a (x::b) st (v.1,some x))) (by simp)
def hemitHdrEll : ∀ (n k : ℕ) (acc : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .emitHdrEll,v,{ st with eS_:=rp n,tmp:=rp k,oR_:=acc }.k_⟩
   (some ⟨some .restHdrEll,(v.1,none),{ st with eS_:=[],tmp:=rp (n+k),oR_:=(delimit (rp n)).reverse++acc }.k_⟩)
   (n+1)
 | 0,k,acc,st,v=>by
  simpa [delimit] using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s2,hN_,tN_,iN_,cF_,ES.u2,ES.s16,ES.u16])
 | n+1,k,acc,st,v=>by
  have hs : sE ⟨some .emitHdrEll,v,{ st with eS_:=rp (n+1),tmp:=rp k,oR_:=acc }.k_⟩ =
    some ⟨some .emitHdrEll,(v.1,some true),{ st with eS_:=rp n,tmp:=rp (k+1),oR_:=true::true::acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s2,rS_,hC_,tC_,iS_,cT_,ES.u2,ES.s14,ES.u14,ES.s16,ES.u16]
  have hadd : n+1+k=n+(k+1):=by omega
  rw [hadd,dRT]
  exact eMo (eST hs (hemitHdrEll n (k+1) (true::true::acc) st (v.1,some true))) (by omega)
def hrestHdrEll : ∀ (n k : ℕ) (st : ES) (v : ExpVar),
  EvT sE ⟨some .restHdrEll,v,{ st with tmp:=rp n,eS_:=rp k }.k_⟩
   (some ⟨some .emitHdrY,(v.1,none),{ st with tmp:=[],eS_:=rp (n+k) }.k_⟩)
   (n+1)
 | 0,k,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s14,hN_,tN_,iN_,cF_,ES.u14])
 | n+1,k,st,v=>by
  have hs : sE ⟨some .restHdrEll,v,{ st with tmp:=rp (n+1),eS_:=rp k }.k_⟩ =
    some ⟨some .restHdrEll,(v.1,some true),{ st with tmp:=rp n,eS_:=rp (k+1) }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s14,rS_,hC_,tC_,iS_,cT_,ES.u14,ES.s2,ES.u2]
  have hadd : n+1+k=n+(k+1):=by omega
  rw [hadd];exact eMo (eST hs (hrestHdrEll n (k+1) st (v.1,some true))) (by omega)
def hemitHdrY : ∀ (a t acc : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .emitHdrY,v,{ st with yD_:=a,tmp:=t,oR_:=acc }.k_⟩
   (some ⟨some .restHdrY,(v.1,none),{ st with yD_:=[],tmp:=a.reverse++t,oR_:=a.reverse++acc }.k_⟩)
   (a.length+1)
 | [],t,acc,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s4,hN_,tN_,iN_,cF_,ES.u4])
 | x::a,t,acc,st,v=>by
  have hs : sE ⟨some .emitHdrY,v,{ st with yD_:=x::a,tmp:=t,oR_:=acc }.k_⟩ =
    some ⟨some .emitHdrY,(v.1,some x),{ st with yD_:=a,tmp:=x::t,oR_:=x::acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s4,hC_,tC_,iS_,gD_,cT_,ES.u4,ES.s14,ES.u14,ES.s16,ES.u16]
  have hr1 : (x::a).reverse++t=a.reverse++(x::t):=by simp
  have hr2 : (x::a).reverse++acc=a.reverse++(x::acc):=by simp
  rw [hr1,hr2];exact eMo (eST hs (hemitHdrY a (x::t) (x::acc) st (v.1,some x))) (by simp)
def hrestHdrY : ∀ (a b : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .restHdrY,v,{ st with tmp:=a,yD_:=b }.k_⟩
   (some ⟨some .startTrial,(v.1,none),{ st with tmp:=[],yD_:=a.reverse++b }.k_⟩)
   (a.length+1)
 | [],b,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s14,hN_,tN_,iN_,cF_,ES.u14])
 | x::a,b,st,v=>by
  have hs : sE ⟨some .restHdrY,v,{ st with tmp:=x::a,yD_:=b }.k_⟩ =
    some ⟨some .restHdrY,(v.1,some x),{ st with tmp:=a,yD_:=x::b }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s14,hC_,tC_,iS_,gD_,cT_,ES.u14,ES.s4,ES.u4]
  have hr : (x::a).reverse++b=a.reverse++(x::b):=by simp
  rw [hr];exact eMo (eST hs (hrestHdrY a (x::b) st (v.1,some x))) (by simp)
def hcopyT : ∀ (n k c : ℕ) (st : ES) (v : ExpVar),
  EvT sE ⟨some .copyT,v,{ st with tS_:=rp n,tmp:=rp k,ctS_:=rp c }.k_⟩
   (some ⟨some .restT,(v.1,none),{ st with tS_:=[],tmp:=rp (n+k),ctS_:=rp (n+c) }.k_⟩)
   (n+1)
 | 0,k,c,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s3,hN_,tN_,iN_,cF_,ES.u3])
 | n+1,k,c,st,v=>by
  have hs : sE ⟨some .copyT,v,{ st with tS_:=rp (n+1),tmp:=rp k,ctS_:=rp c }.k_⟩ =
    some ⟨some .copyT,(v.1,some true),{ st with tS_:=rp n,tmp:=rp (k+1),ctS_:=rp (c+1) }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s3,rS_,hC_,tC_,iS_,cT_,ES.u3,ES.s14,ES.u14,ES.s15,ES.u15]
  have h1 : n+1+k=n+(k+1):=by omega
  have h2 : n+1+c=n+(c+1):=by omega
  rw [h1,h2];exact eMo (eST hs (hcopyT n (k+1) (c+1) st (v.1,some true))) (by omega)
def hrestT : ∀ (n k : ℕ) (st : ES) (v : ExpVar),
  EvT sE ⟨some .restT,v,{ st with tmp:=rp n,tS_:=rp k }.k_⟩
   (some ⟨some .trialReadYs,(v.1,none),{ st with tmp:=[],tS_:=rp (n+k) }.k_⟩)
   (n+1)
 | 0,k,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s14,hN_,tN_,iN_,cF_,ES.u14])
 | n+1,k,st,v=>by
  have hs : sE ⟨some .restT,v,{ st with tmp:=rp (n+1),tS_:=rp k }.k_⟩ =
    some ⟨some .restT,(v.1,some true),{ st with tmp:=rp n,tS_:=rp (k+1) }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s14,rS_,hC_,tC_,iS_,cT_,ES.u14,ES.s3,ES.u3]
  have h1 : n+1+k=n+(k+1):=by omega
  rw [h1];exact eMo (eST hs (hrestT n (k+1) st (v.1,some true))) (by omega)
def hrevYi : ∀ (a b : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .revYi,v,{ st with cR_:=a,tmp:=b }.k_⟩
   (some ⟨some .encYi,(v.1,none),{ st with cR_:=[],tmp:=a.reverse++b }.k_⟩)
   (a.length+1)
 | [],b,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s1,hN_,tN_,iN_,cF_,ES.u1])
 | x::a,b,st,v=>by
  have hs : sE ⟨some .revYi,v,{ st with cR_:=x::a,tmp:=b }.k_⟩ =
    some ⟨some .revYi,(v.1,some x),{ st with cR_:=a,tmp:=x::b }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s1,hC_,tC_,iS_,gD_,cT_,ES.u1,ES.s14,ES.u14]
  have hr : (x::a).reverse++b=a.reverse++(x::b):=by simp
  rw [hr];exact eMo (eST hs (hrevYi a (x::b) st (v.1,some x))) (by simp)
def hencYi : ∀ (a acc : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .encYi,v,{ st with tmp:=a,yB_:=acc }.k_⟩
   (some ⟨some .trialReadYs,(v.1,none),{ st with tmp:=[],yB_:=(delimit a).reverse++acc }.k_⟩)
   (a.length+1)
 | [],acc,st,v=>by
  simpa [delimit] using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s14,hN_,tN_,iN_,cF_,ES.u14,ES.s8,ES.u8])
 | x::a,acc,st,v=>by
  have hs : sE ⟨some .encYi,v,{ st with tmp:=x::a,yB_:=acc }.k_⟩ =
    some ⟨some .encYi,(v.1,some x),{ st with tmp:=a,yB_:=x::true::acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s14,hC_,tC_,iS_,gD_,cT_,ES.u14,ES.s8,ES.u8]
  rw [dRC,aA_]
  exact eMo (eST hs (hencYi a (x::true::acc) st (v.1,some x))) (by simp)
def hrevYsHdr : ∀ (a b : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .revYsHdr,v,{ st with yB_:=a,yA_:=b }.k_⟩
   (some ⟨some .scan,(7,none),{ st with yB_:=[],yA_:=a.reverse++b }.k_⟩)
   (a.length+1)
 | [],b,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s8,hN_,tN_,iN_,cF_,ES.u8])
 | x::a,b,st,v=>by
  have hs : sE ⟨some .revYsHdr,v,{ st with yB_:=x::a,yA_:=b }.k_⟩ =
    some ⟨some .revYsHdr,(v.1,some x),{ st with yB_:=a,yA_:=x::b }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s8,hC_,tC_,iS_,gD_,cT_,ES.u8,ES.s7,ES.u7]
  have hr : (x::a).reverse++b=a.reverse++(x::b):=by simp
  rw [hr];exact eMo (eST hs (hrevYsHdr a (x::b) st (v.1,some x))) (by simp)
def hrevRG : ∀ (a b : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .revRG,v,{ st with cR_:=a,gS_:=b }.k_⟩
   (some ⟨some .pairLoop,(v.1,none),{ st with cR_:=[],gS_:=a.reverse++b }.k_⟩)
   (a.length+1)
 | [],b,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s1,hN_,tN_,iN_,cF_,ES.u1])
 | x::a,b,st,v=>by
  have hs : sE ⟨some .revRG,v,{ st with cR_:=x::a,gS_:=b }.k_⟩ =
    some ⟨some .revRG,(v.1,some x),{ st with cR_:=a,gS_:=x::b }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s1,hC_,tC_,iS_,gD_,cT_,ES.u1,ES.s10,ES.u10]
  have hr : (x::a).reverse++b=a.reverse++(x::b):=by simp
  rw [hr];exact eMo (eST hs (hrevRG a (x::b) st (v.1,some x))) (by simp)
def hreadPairN : ∀ (n k : ℕ) (rest acc : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .readPairN,v,{ st with pB_:=delimit (rp n)++rest,pSv_:=acc,nS_:=rp k }.k_⟩
   (some ⟨some .readPairCN,(v.1,some false),{ st with pB_:=rest,pSv_:=(delimit (rp n)).reverse++acc,nS_:=rp (n+k) }.k_⟩)
   (n+1)
 | 0,k,rest,acc,st,v=>by
  simpa [delimit] using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s5,hC_,tC_,ES.u5,ES.s6,ES.u6];rfl)
 | n+1,k,rest,acc,st,v=>by
  have hs : sE ⟨some .readPairN,v,{ st with pB_:=delimit (rp (n+1))++rest,pSv_:=acc,nS_:=rp k }.k_⟩ =
    some ⟨some .readPairN,(v.1,some true),{ st with pB_:=delimit (rp n)++rest,pSv_:=true::true::acc,nS_:=rp (k+1) }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s5,rS_,delimit,cA_,hC_,tC_,bT_,cT_,ES.u5,ES.s6,ES.u6,gD_,ES.s11,ES.u11]
  have hadd : n+1+k=n+(k+1):=by omega
  rw [hadd,dRT]
  exact eMo (eST hs (hreadPairN n (k+1) rest (true::true::acc) st (v.1,some true))) (by omega)
def hreadPairCN : ∀ (n k : ℕ) (rest acc : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .readPairCN,v,{ st with pB_:=delimit (rp n)++rest,pSv_:=acc,cN_:=rp k }.k_⟩
   (some ⟨some .iLoop,(v.1,some false),{ st with pB_:=rest,pSv_:=(delimit (rp n)).reverse++acc,cN_:=rp (n+k) }.k_⟩)
   (n+1)
 | 0,k,rest,acc,st,v=>by
  simpa [delimit] using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s5,hC_,tC_,ES.u5,ES.s6,ES.u6];rfl)
 | n+1,k,rest,acc,st,v=>by
  have hs : sE ⟨some .readPairCN,v,{ st with pB_:=delimit (rp (n+1))++rest,pSv_:=acc,cN_:=rp k }.k_⟩ =
    some ⟨some .readPairCN,(v.1,some true),{ st with pB_:=delimit (rp n)++rest,pSv_:=true::true::acc,cN_:=rp (k+1) }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s5,rS_,delimit,cA_,hC_,tC_,bT_,cT_,ES.u5,ES.s6,ES.u6,gD_,ES.s12,ES.u12]
  have hadd : n+1+k=n+(k+1):=by omega
  rw [hadd,dRT]
  exact eMo (eST hs (hreadPairCN n (k+1) rest (true::true::acc) st (v.1,some true))) (by omega)
def hrestPairsBuf : ∀ (a b : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .restPairsBuf,v,{ st with pSv_:=a,pB_:=b }.k_⟩
   (some ⟨some .drainTrialYs,(v.1,none),{ st with pSv_:=[],pB_:=a.reverse++b }.k_⟩)
   (a.length+1)
 | [],b,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s6,hN_,tN_,iN_,cF_,ES.u6])
 | x::a,b,st,v=>by
  have hs : sE ⟨some .restPairsBuf,v,{ st with pSv_:=x::a,pB_:=b }.k_⟩ =
    some ⟨some .restPairsBuf,(v.1,some x),{ st with pSv_:=a,pB_:=x::b }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s6,hC_,tC_,iS_,gD_,cT_,ES.u6,ES.s5,ES.u5]
  have hr : (x::a).reverse++b=a.reverse++(x::b):=by simp
  rw [hr];exact eMo (eST hs (hrestPairsBuf a (x::b) st (v.1,some x))) (by simp)
def hdrainTrialYs : ∀ (a : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .drainTrialYs,v,{ st with yA_:=a }.k_⟩
   (some ⟨some .drainTrialRG,(v.1,none),{ st with yA_:=[] }.k_⟩)
   (a.length+1)
 | [],st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s7,hN_,tN_,iN_,cF_,ES.u7])
 | x::a,st,v=>by
  have hs : sE ⟨some .drainTrialYs,v,{ st with yA_:=x::a }.k_⟩ =
    some ⟨some .drainTrialYs,(v.1,some x),{ st with yA_:=a }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s7,hC_,tC_,iS_,cT_,ES.u7]
  exact eMo (eST hs (hdrainTrialYs a st (v.1,some x))) (by simp)
def hdrainTrialRG : ∀ (a : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .drainTrialRG,v,{ st with gS_:=a }.k_⟩
   (some ⟨some .startTrial,(v.1,none),{ st with gS_:=[] }.k_⟩)
   (a.length+1)
 | [],st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s10,hN_,tN_,iN_,cF_,ES.u10])
 | x::a,st,v=>by
  have hs : sE ⟨some .drainTrialRG,v,{ st with gS_:=x::a }.k_⟩ =
    some ⟨some .drainTrialRG,(v.1,some x),{ st with gS_:=a }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s10,hC_,tC_,iS_,cT_,ES.u10]
  exact eMo (eST hs (hdrainTrialRG a st (v.1,some x))) (by simp)
def hpopCurY : ∀ (yi rest acc : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .popCurY,v,{ st with yA_:=delimit yi++rest,tmp:=acc }.k_⟩
   (some ⟨some .revCurY,(v.1,some false),{ st with yA_:=rest,tmp:=(delimit yi).reverse++acc }.k_⟩)
   (yi.length+1)
 | [],rest,acc,st,v=>by
  simpa [delimit] using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s7,hC_,tC_,ES.u7,ES.s14,ES.u14];rfl)
 | b::yi,rest,acc,st,v=>by
  have hs : sE ⟨some .popCurY,v,{ st with yA_:=delimit (b::yi)++rest,tmp:=acc }.k_⟩ =
    some ⟨some .popCurY,(v.1,some b),{ st with yA_:=delimit yi++rest,tmp:=b::true::acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s7,delimit,cA_,hC_,tC_,bT_,cT_,ES.u7,ES.s14,ES.u14,gD_]
  rw [dRC,aA_]
  exact eMo (eST hs (hpopCurY yi rest (b::true::acc) st (v.1,some b))) (by simp)
def hrevCurY : ∀ (a b : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .revCurY,v,{ st with tmp:=a,curY:=b }.k_⟩
   (some ⟨some .emitSkip,(v.1,none),{ st with tmp:=[],curY:=a.reverse++b }.k_⟩)
   (a.length+1)
 | [],b,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s14,hN_,tN_,iN_,cF_,ES.u14])
 | x::a,b,st,v=>by
  have hs : sE ⟨some .revCurY,v,{ st with tmp:=x::a,curY:=b }.k_⟩ =
    some ⟨some .revCurY,(v.1,some x),{ st with tmp:=a,curY:=x::b }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s14,hC_,tC_,iS_,gD_,cT_,ES.u14,ES.s9,ES.u9]
  have hr : (x::a).reverse++b=a.reverse++(x::b):=by simp
  rw [hr];exact eMo (eST hs (hrevCurY a (x::b) st (v.1,some x))) (by simp)
def hemitSkip : ∀ (n k : ℕ) (acc : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .emitSkip,v,{ st with skS_:=rp n,tmp:=rp k,oR_:=acc }.k_⟩
   (some ⟨some .restSkip,(v.1,none),{ st with skS_:=[],tmp:=rp (n+k),oR_:=(delimit (rp n)).reverse++acc }.k_⟩)
   (n+1)
 | 0,k,acc,st,v=>by
  simpa [delimit] using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s13,hN_,tN_,iN_,cF_,ES.u13,ES.s16,ES.u16])
 | n+1,k,acc,st,v=>by
  have hs : sE ⟨some .emitSkip,v,{ st with skS_:=rp (n+1),tmp:=rp k,oR_:=acc }.k_⟩ =
    some ⟨some .emitSkip,(v.1,some true),{ st with skS_:=rp n,tmp:=rp (k+1),oR_:=true::true::acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s13,rS_,hC_,tC_,iS_,cT_,ES.u13,ES.s14,ES.u14,ES.s16,ES.u16]
  have h1 : n+1+k=n+(k+1):=by omega
  rw [h1,dRT]
  exact eMo (eST hs (hemitSkip n (k+1) (true::true::acc) st (v.1,some true))) (by omega)
def hrestSkip : ∀ (n k : ℕ) (st : ES) (v : ExpVar),
  EvT sE ⟨some .restSkip,v,{ st with tmp:=rp n,skS_:=rp k }.k_⟩
   (some ⟨some .emitN,(v.1,none),{ st with tmp:=[],skS_:=rp (n+k) }.k_⟩)
   (n+1)
 | 0,k,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s14,hN_,tN_,iN_,cF_,ES.u14])
 | n+1,k,st,v=>by
  have hs : sE ⟨some .restSkip,v,{ st with tmp:=rp (n+1),skS_:=rp k }.k_⟩ =
    some ⟨some .restSkip,(v.1,some true),{ st with tmp:=rp n,skS_:=rp (k+1) }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s14,rS_,hC_,tC_,iS_,cT_,ES.u14,ES.s13,ES.u13]
  have h1 : n+1+k=n+(k+1):=by omega
  rw [h1];exact eMo (eST hs (hrestSkip n (k+1) st (v.1,some true))) (by omega)
def hemitN : ∀ (n k : ℕ) (acc : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .emitN,v,{ st with nS_:=rp n,tmp:=rp k,oR_:=acc }.k_⟩
   (some ⟨some .restN,(v.1,none),{ st with nS_:=[],tmp:=rp (n+k),oR_:=(delimit (rp n)).reverse++acc }.k_⟩)
   (n+1)
 | 0,k,acc,st,v=>by
  simpa [delimit] using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s11,hN_,tN_,iN_,cF_,ES.u11,ES.s16,ES.u16])
 | n+1,k,acc,st,v=>by
  have hs : sE ⟨some .emitN,v,{ st with nS_:=rp (n+1),tmp:=rp k,oR_:=acc }.k_⟩ =
    some ⟨some .emitN,(v.1,some true),{ st with nS_:=rp n,tmp:=rp (k+1),oR_:=true::true::acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s11,rS_,hC_,tC_,iS_,cT_,ES.u11,ES.s14,ES.u14,ES.s16,ES.u16]
  have h1 : n+1+k=n+(k+1):=by omega
  rw [h1,dRT]
  exact eMo (eST hs (hemitN n (k+1) (true::true::acc) st (v.1,some true))) (by omega)
def hrestN : ∀ (n k : ℕ) (st : ES) (v : ExpVar),
  EvT sE ⟨some .restN,v,{ st with tmp:=rp n,nS_:=rp k }.k_⟩
   (some ⟨some .revBefToTmp,(v.1,none),{ st with tmp:=[],nS_:=rp (n+k) }.k_⟩)
   (n+1)
 | 0,k,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s14,hN_,tN_,iN_,cF_,ES.u14])
 | n+1,k,st,v=>by
  have hs : sE ⟨some .restN,v,{ st with tmp:=rp (n+1),nS_:=rp k }.k_⟩ =
    some ⟨some .restN,(v.1,some true),{ st with tmp:=rp n,nS_:=rp (k+1) }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s14,rS_,hC_,tC_,iS_,cT_,ES.u14,ES.s11,ES.u11]
  have h1 : n+1+k=n+(k+1):=by omega
  rw [h1];exact eMo (eST hs (hrestN n (k+1) st (v.1,some true))) (by omega)
def hrevBefToTmp : ∀ (a b : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .revBefToTmp,v,{ st with yB_:=a,tmp:=b }.k_⟩
   (some ⟨some .emitBef,(v.1,none),{ st with yB_:=[],tmp:=a.reverse++b }.k_⟩)
   (a.length+1)
 | [],b,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s8,hN_,tN_,iN_,cF_,ES.u8])
 | x::a,b,st,v=>by
  have hs : sE ⟨some .revBefToTmp,v,{ st with yB_:=x::a,tmp:=b }.k_⟩ =
    some ⟨some .revBefToTmp,(v.1,some x),{ st with yB_:=a,tmp:=x::b }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s8,hC_,tC_,iS_,gD_,cT_,ES.u8,ES.s14,ES.u14]
  have hr : (x::a).reverse++b=a.reverse++(x::b):=by simp
  rw [hr];exact eMo (eST hs (hrevBefToTmp a (x::b) st (v.1,some x))) (by simp)
def hemitBef : ∀ (a b acc : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .emitBef,v,{ st with tmp:=a,yB_:=b,oR_:=acc }.k_⟩
   (some ⟨some .emitYDel,(v.1,none),{ st with tmp:=[],yB_:=a.reverse++b,oR_:=(delBody a).reverse++acc }.k_⟩)
   (a.length+1)
 | [],b,acc,st,v=>by
  simpa [delBody] using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s14,hN_,tN_,iN_,cF_,ES.u14])
 | x::a,b,acc,st,v=>by
  have hs : sE ⟨some .emitBef,v,{ st with tmp:=x::a,yB_:=b,oR_:=acc }.k_⟩ =
    some ⟨some .emitBef,(v.1,some x),{ st with tmp:=a,yB_:=x::b,oR_:=x::true::acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s14,hC_,tC_,iS_,gD_,cT_,ES.u14,ES.s8,ES.u8,ES.s16,ES.u16]
  have hr : (x::a).reverse++b=a.reverse++(x::b):=by simp
  rw [hr,delBody_reverse_cons,aA_]
  exact eMo (eST hs (hemitBef a (x::b) (x::true::acc) st (v.1,some x))) (by simp)
def hemitYDel : ∀ (a t acc : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .emitYDel,v,{ st with yD_:=a,tmp:=t,oR_:=acc }.k_⟩
   (some ⟨some .restYDel,(v.1,none),{ st with yD_:=[],tmp:=a.reverse++t,oR_:=(delBody a).reverse++acc }.k_⟩)
   (a.length+1)
 | [],t,acc,st,v=>by
  simpa [delBody] using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s4,hN_,tN_,iN_,cF_,ES.u4])
 | x::a,t,acc,st,v=>by
  have hs : sE ⟨some .emitYDel,v,{ st with yD_:=x::a,tmp:=t,oR_:=acc }.k_⟩ =
    some ⟨some .emitYDel,(v.1,some x),{ st with yD_:=a,tmp:=x::t,oR_:=x::true::acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s4,hC_,tC_,iS_,gD_,cT_,ES.u4,ES.s14,ES.u14,ES.s16,ES.u16]
  have hr : (x::a).reverse++t=a.reverse++(x::t):=by simp
  rw [hr,delBody_reverse_cons,aA_]
  exact eMo (eST hs (hemitYDel a (x::t) (x::true::acc) st (v.1,some x))) (by simp)
def hrestYDel : ∀ (a b : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .restYDel,v,{ st with tmp:=a,yD_:=b }.k_⟩
   (some ⟨some .emitAfter,(v.1,none),{ st with tmp:=[],yD_:=a.reverse++b }.k_⟩)
   (a.length+1)
 | [],b,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s14,hN_,tN_,iN_,cF_,ES.u14])
 | x::a,b,st,v=>by
  have hs : sE ⟨some .restYDel,v,{ st with tmp:=x::a,yD_:=b }.k_⟩ =
    some ⟨some .restYDel,(v.1,some x),{ st with tmp:=a,yD_:=x::b }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s14,hC_,tC_,iS_,gD_,cT_,ES.u14,ES.s4,ES.u4]
  have hr : (x::a).reverse++b=a.reverse++(x::b):=by simp
  rw [hr];exact eMo (eST hs (hrestYDel a (x::b) st (v.1,some x))) (by simp)
def hemitAfter : ∀ (a t acc : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .emitAfter,v,{ st with yA_:=a,tmp:=t,oR_:=acc }.k_⟩
   (some ⟨some .restAfter,(v.1,none),{ st with yA_:=[],tmp:=a.reverse++t,oR_:=(delimit a).reverse++acc }.k_⟩)
   (a.length+1)
 | [],t,acc,st,v=>by
  simpa [delimit] using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s7,hN_,tN_,iN_,cF_,ES.u7,ES.s16,ES.u16])
 | x::a,t,acc,st,v=>by
  have hs : sE ⟨some .emitAfter,v,{ st with yA_:=x::a,tmp:=t,oR_:=acc }.k_⟩ =
    some ⟨some .emitAfter,(v.1,some x),{ st with yA_:=a,tmp:=x::t,oR_:=x::true::acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s7,hC_,tC_,iS_,gD_,cT_,ES.u7,ES.s14,ES.u14,ES.s16,ES.u16]
  have hr : (x::a).reverse++t=a.reverse++(x::t):=by simp
  rw [hr,dRC,aA_]
  exact eMo (eST hs (hemitAfter a (x::t) (x::true::acc) st (v.1,some x))) (by simp)
def hrestAfter : ∀ (a b : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .restAfter,v,{ st with tmp:=a,yA_:=b }.k_⟩
   (some ⟨some .emitRG,(v.1,none),{ st with tmp:=[],yA_:=a.reverse++b }.k_⟩)
   (a.length+1)
 | [],b,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s14,hN_,tN_,iN_,cF_,ES.u14])
 | x::a,b,st,v=>by
  have hs : sE ⟨some .restAfter,v,{ st with tmp:=x::a,yA_:=b }.k_⟩ =
    some ⟨some .restAfter,(v.1,some x),{ st with tmp:=a,yA_:=x::b }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s14,hC_,tC_,iS_,gD_,cT_,ES.u14,ES.s7,ES.u7]
  have hr : (x::a).reverse++b=a.reverse++(x::b):=by simp
  rw [hr];exact eMo (eST hs (hrestAfter a (x::b) st (v.1,some x))) (by simp)
def hrestRG : ∀ (a b : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .restRG,v,{ st with tmp:=a,gS_:=b }.k_⟩
   (some ⟨some .restCN,(v.1,none),{ st with tmp:=[],gS_:=a.reverse++b }.k_⟩)
   (a.length+1)
 | [],b,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s14,hN_,tN_,iN_,cF_,ES.u14])
 | x::a,b,st,v=>by
  have hs : sE ⟨some .restRG,v,{ st with tmp:=x::a,gS_:=b }.k_⟩ =
    some ⟨some .restRG,(v.1,some x),{ st with tmp:=a,gS_:=x::b }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s14,hC_,tC_,iS_,gD_,cT_,ES.u14,ES.s10,ES.u10]
  have hr : (x::a).reverse++b=a.reverse++(x::b):=by simp
  rw [hr];exact eMo (eST hs (hrestRG a (x::b) st (v.1,some x))) (by simp)
def hrestCN : ∀ (n k : ℕ) (st : ES) (v : ExpVar),
  EvT sE ⟨some .restCN,v,{ st with ctS_:=rp n,cN_:=rp k }.k_⟩
   (some ⟨some .pushCurToBef,(v.1,none),{ st with ctS_:=[],cN_:=rp (n+k) }.k_⟩)
   (n+1)
 | 0,k,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s15,hN_,tN_,iN_,cF_,ES.u15])
 | n+1,k,st,v=>by
  have hs : sE ⟨some .restCN,v,{ st with ctS_:=rp (n+1),cN_:=rp k }.k_⟩ =
    some ⟨some .restCN,(v.1,some true),{ st with ctS_:=rp n,cN_:=rp (k+1) }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s15,rS_,hC_,tC_,iS_,cT_,ES.u15,ES.s12,ES.u12]
  have h1 : n+1+k=n+(k+1):=by omega
  rw [h1];exact eMo (eST hs (hrestCN n (k+1) st (v.1,some true))) (by omega)
def hemitRG : ∀ (cn : ℕ) (rg prevRev acc : List Bool) (done : ℕ) (st : ES) (v : ExpVar),
  EvT sE
   ⟨some .emitRG,v,{ st with cN_:=rp cn,ctS_:=rp done,gS_:=rg,tmp:=prevRev,oR_:=acc }.k_⟩
   (some ⟨some .pushCurToBef,(v.1,none),
    { st with cN_:=rp (cn+done),ctS_:=[],gS_:=prevRev.reverse++rg,tmp:=[],oR_:=(delimit (rg.take cn)).reverse++acc }.k_⟩)
   (4 * cn+2 * prevRev.length+done+6)
 | 0,rg,prevRev,acc,done,st,v=>by
  have hs : sE ⟨some .emitRG,v,{ st with cN_:=[],ctS_:=rp done,gS_:=rg,tmp:=prevRev,oR_:=acc }.k_⟩ =
    some ⟨some .restRG,(v.1,none),{ st with cN_:=[],ctS_:=rp done,gS_:=rg,tmp:=prevRev,oR_:=false::acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s12,hN_,tN_,iN_,cF_,ES.u12,ES.s16,ES.u16]
  have h1:=hrestRG prevRev rg { st with cN_:=[],ctS_:=rp done,oR_:=false::acc } (v.1,none)
  have h2:=hrestCN done 0 { st with gS_:=prevRev.reverse++rg,tmp:=[],oR_:=false::acc } (v.1,none)
  simpa [delimit] using eCh (eST hs h1) h2 (by omega)
 | cn+1,[],prevRev,acc,done,st,v=>by
  have hs : sE ⟨some .emitRG,v,{ st with cN_:=rp (cn+1),ctS_:=rp done,gS_:=[],tmp:=prevRev,oR_:=acc }.k_⟩ =
    some ⟨some .restRG,(v.1,none),{ st with cN_:=rp cn,ctS_:=rp (done+1),gS_:=[],tmp:=prevRev,oR_:=false::acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s12,rS_,hC_,tC_,iS_,cT_,ES.u12,ES.s15,ES.u15,ES.s10,hN_,tN_,iN_,cF_,ES.u10,ES.s16,ES.u16]
  have h1:=hrestRG prevRev [] { st with cN_:=rp cn,ctS_:=rp (done+1),oR_:=false::acc } (v.1,none)
  have h2:=hrestCN (done+1) cn { st with gS_:=prevRev.reverse++[],tmp:=[],oR_:=false::acc } (v.1,none)
  have hadd : done+1+cn=cn+1+done:=by omega
  rw [hadd] at h2
  simpa [delimit] using eCh (eST hs h1) h2 (by omega)
 | cn+1,b::rs,prevRev,acc,done,st,v=>by
  have hs : sE ⟨some .emitRG,v,{ st with cN_:=rp (cn+1),ctS_:=rp done,gS_:=b::rs,tmp:=prevRev,oR_:=acc }.k_⟩ =
    some ⟨some .emitRG,(v.1,some b),{ st with cN_:=rp cn,ctS_:=rp (done+1),gS_:=rs,tmp:=b::prevRev,oR_:=b::true::acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s12,rS_,hC_,tC_,iS_,gD_,cT_,ES.u12,ES.s15,ES.u15,ES.s10,ES.u10,ES.s14,ES.u14,ES.s16,ES.u16]
  have hrec:=hemitRG cn rs (b::prevRev) (b::true::acc) (done+1) st (v.1,some b)
  have hadd : cn+(done+1)=cn+1+done:=by omega
  have hr : (b::prevRev).reverse++rs=prevRev.reverse++(b::rs):=by simp
  have hout : (delimit (rs.take cn)).reverse++(b::true::acc)=(delimit ((b::rs).take (cn+1))).reverse++acc:=by
   simp [dRC]
  rw [hadd,hr,hout] at hrec
  exact eMo (eST hs hrec) (by simp only [lC_];omega)
def hpushCurToBef : ∀ (a b : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .pushCurToBef,v,{ st with curY:=a,yB_:=b }.k_⟩
   (some ⟨some .addEllToSkip,(v.1,none),{ st with curY:=[],yB_:=a.reverse++b }.k_⟩)
   (a.length+1)
 | [],b,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s9,hN_,tN_,iN_,cF_,ES.u9])
 | x::a,b,st,v=>by
  have hs : sE ⟨some .pushCurToBef,v,{ st with curY:=x::a,yB_:=b }.k_⟩ =
    some ⟨some .pushCurToBef,(v.1,some x),{ st with curY:=a,yB_:=x::b }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s9,hC_,tC_,iS_,gD_,cT_,ES.u9,ES.s8,ES.u8]
  have hr : (x::a).reverse++b=a.reverse++(x::b):=by simp
  rw [hr];exact eMo (eST hs (hpushCurToBef a (x::b) st (v.1,some x))) (by simp)
def haddEllToSkip : ∀ (n k s : ℕ) (st : ES) (v : ExpVar),
  EvT sE ⟨some .addEllToSkip,v,{ st with eS_:=rp n,tmp:=rp k,skS_:=rp s }.k_⟩
   (some ⟨some .restEllSkip,(v.1,none),{ st with eS_:=[],tmp:=rp (n+k),skS_:=rp (n+s) }.k_⟩)
   (n+1)
 | 0,k,s,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s2,hN_,tN_,iN_,cF_,ES.u2])
 | n+1,k,s,st,v=>by
  have hs : sE ⟨some .addEllToSkip,v,{ st with eS_:=rp (n+1),tmp:=rp k,skS_:=rp s }.k_⟩ =
    some ⟨some .addEllToSkip,(v.1,some true),{ st with eS_:=rp n,tmp:=rp (k+1),skS_:=rp (s+1) }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s2,rS_,hC_,tC_,iS_,cT_,ES.u2,ES.s14,ES.u14,ES.s13,ES.u13]
  have h1 : n+1+k=n+(k+1):=by omega
  have h2 : n+1+s=n+(s+1):=by omega
  rw [h1,h2];exact eMo (eST hs (haddEllToSkip n (k+1) (s+1) st (v.1,some true))) (by omega)
def hrestEllSkip : ∀ (n k : ℕ) (st : ES) (v : ExpVar),
  EvT sE ⟨some .restEllSkip,v,{ st with tmp:=rp n,eS_:=rp k }.k_⟩
   (some ⟨some .iLoop,(v.1,none),{ st with tmp:=[],eS_:=rp (n+k) }.k_⟩)
   (n+1)
 | 0,k,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s14,hN_,tN_,iN_,cF_,ES.u14])
 | n+1,k,st,v=>by
  have hs : sE ⟨some .restEllSkip,v,{ st with tmp:=rp (n+1),eS_:=rp k }.k_⟩ =
    some ⟨some .restEllSkip,(v.1,some true),{ st with tmp:=rp n,eS_:=rp (k+1) }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s14,rS_,hC_,tC_,iS_,cT_,ES.u14,ES.s2,ES.u2]
  have h1 : n+1+k=n+(k+1):=by omega
  rw [h1];exact eMo (eST hs (hrestEllSkip n (k+1) st (v.1,some true))) (by omega)
def hdrainSkip : ∀ (n : ℕ) (st : ES) (v : ExpVar),
  EvT sE ⟨some .drainSkip,v,{ st with skS_:=rp n }.k_⟩
   (some ⟨some .drainPairN,(v.1,none),{ st with skS_:=[] }.k_⟩) (n+1)
 | 0,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s13,hN_,tN_,iN_,cF_,ES.u13])
 | n+1,st,v=>by
  have hs : sE ⟨some .drainSkip,v,{ st with skS_:=rp (n+1) }.k_⟩ =
    some ⟨some .drainSkip,(v.1,some true),{ st with skS_:=rp n }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s13,rS_,hC_,tC_,iS_,cT_,ES.u13]
  exact eMo (eST hs (hdrainSkip n st (v.1,some true))) (by omega)
def hdrainPairN : ∀ (n : ℕ) (st : ES) (v : ExpVar),
  EvT sE ⟨some .drainPairN,v,{ st with nS_:=rp n }.k_⟩
   (some ⟨some .drainPairCN,(v.1,none),{ st with nS_:=[] }.k_⟩) (n+1)
 | 0,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s11,hN_,tN_,iN_,cF_,ES.u11])
 | n+1,st,v=>by
  have hs : sE ⟨some .drainPairN,v,{ st with nS_:=rp (n+1) }.k_⟩ =
    some ⟨some .drainPairN,(v.1,some true),{ st with nS_:=rp n }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s11,rS_,hC_,tC_,iS_,cT_,ES.u11]
  exact eMo (eST hs (hdrainPairN n st (v.1,some true))) (by omega)
def hdrainPairCN : ∀ (n : ℕ) (st : ES) (v : ExpVar),
  EvT sE ⟨some .drainPairCN,v,{ st with cN_:=rp n }.k_⟩
   (some ⟨some .revBefToAfter,(v.1,none),{ st with cN_:=[] }.k_⟩) (n+1)
 | 0,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s12,hN_,tN_,iN_,cF_,ES.u12])
 | n+1,st,v=>by
  have hs : sE ⟨some .drainPairCN,v,{ st with cN_:=rp (n+1) }.k_⟩ =
    some ⟨some .drainPairCN,(v.1,some true),{ st with cN_:=rp n }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s12,rS_,hC_,tC_,iS_,cT_,ES.u12]
  exact eMo (eST hs (hdrainPairCN n st (v.1,some true))) (by omega)
def hrevBefToAfter : ∀ (a b : List Bool) (st : ES) (v : ExpVar),
  EvT sE ⟨some .revBefToAfter,v,{ st with yB_:=a,yA_:=b }.k_⟩
   (some ⟨some .pairLoop,(v.1,none),{ st with yB_:=[],yA_:=a.reverse++b }.k_⟩)
   (a.length+1)
 | [],b,st,v=>by
  simpa using eSt (by simp only [sE,TM2.step,eP,stepAux,ES.s8,hN_,tN_,iN_,cF_,ES.u8])
 | x::a,b,st,v=>by
  have hs : sE ⟨some .revBefToAfter,v,{ st with yB_:=x::a,yA_:=b }.k_⟩ =
    some ⟨some .revBefToAfter,(v.1,some x),{ st with yB_:=a,yA_:=x::b }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s8,hC_,tC_,iS_,gD_,cT_,ES.u8,ES.s7,ES.u7]
  have hr : (x::a).reverse++b=a.reverse++(x::b):=by simp
  rw [hr];exact eMo (eST hs (hrevBefToAfter a (x::b) st (v.1,some x))) (by simp)
def pE_ (ps : List (ℕ × ℕ)) : List Bool :=
 encB (ps.flatMap fun p=>[rp p.1,rp p.2])
lemma pairsEnc_nil : pE_ []=[]:=rfl
lemma pairsEnc_cons (n cn : ℕ) (ps : List (ℕ × ℕ)) :
  pE_ ((n,cn)::ps)=delimit (rp n)++delimit (rp cn)++pE_ ps:=by
 simp [pE_,encB]
lemma pairsEnc_append (ps₁ ps₂ : List (ℕ × ℕ)) :
  pE_ (ps₁ ++ ps₂)=pE_ ps₁ ++ pE_ ps₂ := by
 simp [pE_,encB]
lemma pairsEnc_mem_le {ps : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ ps) :
   p.1 ≤ (pE_ ps).length ∧ p.2 ≤ (pE_ ps).length:=by
 induction ps with
 | nil=>simp at hp
 | cons q qs ih =>
   rcases q with ⟨n,cn⟩
   rw [pairsEnc_cons]
   simp only [lA_,lDl,lP_]
   rcases List.mem_cons.mp hp with rfl | hmem
   · exact ⟨by omega,by omega⟩
   · have ⟨h1,h2⟩ := ih hmem;exact ⟨by omega,by omega⟩
lemma delimit_ne_nil (w : List Bool) : delimit w ≠ []:=by cases w <;> simp [delimit]
lemma delBody_triple_rev (W1 W2 W3 acc : List Bool) :
  (delimit W3).reverse++((delBody W2).reverse++((delBody W1).reverse++acc)) =
   (delimit (W1++W2++W3)).reverse++acc:=by
 simp [delimit_eq_delBody,delBody_append]
lemma hhdrPairLoopSome :
  ∀ (D : ℕ) (s acc : List Bool) (ps : List (ℕ × ℕ)) (rest : List Bool) (st : ES) (v : ExpVar),
   tPr_ D s=some (ps,rest) →
   ∃ m' : Fin 8,Nonempty (EvT sE
    ⟨some .hdrPairLoop,v,{ st with inp:=s,cR_:=[],ctS_:=rp D,pSv_:=acc }.k_⟩
    (some ⟨some .revPairsHdr,(m',none),{ st with inp:=rest,cR_:=[],ctS_:=[],pSv_:=(pE_ ps).reverse++acc }.k_⟩)
    (s.length - rest.length+4 * D+1))
 | 0,s,acc,ps,rest,st,v,htp=>by
  simp only [tPr_,osI,Prod.mk.injEq] at htp
  rcases htp with ⟨rfl,rfl⟩
  refine ⟨v.1,⟨eMo (eSt ?_) (by omega)⟩⟩
  simp only [sE,TM2.step,eP,stepAux,ES.s15,ES.u15]
  rfl
 | D+1,s,acc,ps,rest,st,v,htp=>by
  simp only [tPr_] at htp
  cases hs1 : scB [] s with
  | none=>simp [hs1] at htp
  | some p1 =>
   rcases p1 with ⟨bN,r1⟩;simp only [hs1] at htp
   cases hs2 : scB [] r1 with
   | none=>simp [hs2] at htp
   | some p2 =>
    rcases p2 with ⟨bCN,r2⟩;simp only [hs2] at htp
    cases htp' : tPr_ D r2 with
    | none=>simp [htp'] at htp
    | some q =>
     rcases q with ⟨ps',r3⟩;simp only [htp',osI,Prod.mk.injEq] at htp
     rcases htp with ⟨rfl,rfl⟩
     have ⟨hl1,_⟩ := scBL hs1;simp only [lN_,nZ_] at hl1
     have ⟨hl2,_⟩ := scBL hs2;simp only [lN_,nZ_] at hl2
     have ⟨_,hlr⟩ := takePairs_length htp'
     have hstep : sE ⟨some .hdrPairLoop,v,{ st with inp:=s,cR_:=[],ctS_:=rp (D+1),pSv_:=acc }.k_⟩ =
       some ⟨some .scan,(4,none),{ st with inp:=s,cR_:=[],ctS_:=rp D,pSv_:=acc }.k_⟩ := by
      simp only [sE,TM2.step,eP,stepAux,ES.s15,rS_,hC_,tC_,iS_,cT_,ES.u15]
     have hc1:=hscanSome s [] bN r1 { st with ctS_:=rp D,pSv_:=acc } 4 none hs1
     have hc2:=hencPairN bN.reverse acc { st with inp:=r1,ctS_:=rp D } (4,some false)
     simp only [lR_] at hc2
     let acc1:=(delimit (rp bN.length)).reverse++acc
     have hc3:=hscanSome r1 [] bCN r2 { st with ctS_:=rp D,pSv_:=acc1 } 5 none hs2
     have hc4:=hencPairCN bCN.reverse acc1 { st with inp:=r2,ctS_:=rp D } (5,some false)
     simp only [lR_] at hc4
     let acc2:=(delimit (rp bCN.length)).reverse++acc1
     obtain ⟨m',⟨hrec⟩⟩ := hhdrPairLoopSome D r2 acc2 ps' r3 st (5,none) htp'
     have hacc : (pE_ ps').reverse++acc2=(pE_ ((bN.length,bCN.length)::ps')).reverse++acc:=by
      simp [acc2,acc1,pairsEnc_cons]
     rw [hacc] at hrec
     refine ⟨m',⟨eCh (eST hstep (eAp (eAp hc1 hc2) (eAp hc3 hc4))) hrec ?_⟩⟩
     simp only [lN_,nZ_];omega
lemma hhdrPairLoopNone :
   ∀ (D : ℕ) (s acc : List Bool) (st : ES) (v : ExpVar),
     tPr_ D s=none →
     ∃ (v' : ExpVar) (st' : ES),
       st'.inp=[] ∧ st'.oR_=st.oR_ ∧ st'.out=st.out ∧
       dC_ st'.k_ 14 ≤ dC_ { st with cR_:=[],ctS_:=rp D,pSv_:=acc }.k_ 14+s.length ∧
       Nonempty (EvT sE
         ⟨some .hdrPairLoop,v,{ st with inp:=s,cR_:=[],ctS_:=rp D,pSv_:=acc }.k_⟩
         (some ⟨some (.drain 0),v',st'.k_⟩)
         (2 * s.length+4 * D+4))
 | 0,s,acc,st,v,htp=>by simp [tPr_] at htp
 | D+1,s,acc,st,v,htp=>by
   have hstep : sE ⟨some .hdrPairLoop,v,{ st with inp:=s,cR_:=[],ctS_:=rp (D+1),pSv_:=acc }.k_⟩ =
       some ⟨some .scan,(4,none),{ st with inp:=s,cR_:=[],ctS_:=rp D,pSv_:=acc }.k_⟩ := by
     simp only [sE,TM2.step,eP,stepAux,ES.s15,rS_,hC_,tC_,iS_,cT_,ES.u15]
   simp only [tPr_] at htp
   cases hs1 : scB [] s with
   | none =>
     obtain ⟨acc',hlen,⟨hsc⟩⟩ := hscanNone s [] { st with ctS_:=rp D,pSv_:=acc } 4 none hs1
     refine ⟨(4,none),{ st with inp:=[],cR_:=acc',ctS_:=rp D,pSv_:=acc },rfl,rfl,rfl,?_,
       ⟨eMo (eST hstep hsc) (by omega)⟩⟩
     simp only [drainCost_eq,lN_,lP_] at hlen ⊢;omega
   | some p1 =>
     rcases p1 with ⟨bN,r1⟩;simp only [hs1] at htp
     have ⟨hl1,_⟩ := scBL hs1;simp only [lN_,nZ_] at hl1
     have hc1:=hscanSome s [] bN r1 { st with ctS_:=rp D,pSv_:=acc } 4 none hs1
     have hc2:=hencPairN bN.reverse acc { st with inp:=r1,ctS_:=rp D } (4,some false)
     simp only [lR_] at hc2
     let acc1:=(delimit (rp bN.length)).reverse++acc
     cases hs2 : scB [] r1 with
     | none =>
       obtain ⟨acc',hlen,⟨hsc⟩⟩ := hscanNone r1 [] { st with ctS_:=rp D,pSv_:=acc1 } 5 none hs2
       refine ⟨(5,none),{ st with inp:=[],cR_:=acc',ctS_:=rp D,pSv_:=acc1 },rfl,rfl,rfl,?_,
         ⟨eCh (eST hstep (eAp hc1 hc2)) hsc ?_⟩⟩
       · simp only [drainCost_eq,acc1,lA_,lR_,lDl,lP_,lN_] at hlen ⊢;omega
       · simp only [lN_,nZ_];omega
     | some p2 =>
       rcases p2 with ⟨bCN,r2⟩;simp only [hs2] at htp
       have ⟨hl2,_⟩ := scBL hs2;simp only [lN_,nZ_] at hl2
       have hc3:=hscanSome r1 [] bCN r2 { st with ctS_:=rp D,pSv_:=acc1 } 5 none hs2
       have hc4:=hencPairCN bCN.reverse acc1 { st with inp:=r2,ctS_:=rp D } (5,some false)
       simp only [lR_] at hc4
       let acc2:=(delimit (rp bCN.length)).reverse++acc1
       cases htp' : tPr_ D r2 with
       | some q=>simp [htp'] at htp
       | none =>
         obtain ⟨v',st',hi,ho1,ho2,hdc,⟨hrec⟩⟩ := hhdrPairLoopNone D r2 acc2 st (5,none) htp'
         refine ⟨v',st',hi,ho1,ho2,?_,
           ⟨eCh (eST hstep (eAp (eAp hc1 hc2) (eAp hc3 hc4))) hrec ?_⟩⟩
         · simp only [drainCost_eq,acc2,acc1,lA_,lR_,lDl,lP_,lN_] at hdc ⊢;omega
         · simp only [lN_,nZ_];omega
lemma htrialReadYsSome :
  ∀ (m : ℕ) (s acc : List Bool) (ys : List (List Bool)) (rest : List Bool) (st : ES) (v : ExpVar),
   tBk_ m s=some (ys,rest) →
   ∃ m' : Fin 8,Nonempty (EvT sE
    ⟨some .trialReadYs,v,{ st with inp:=s,cR_:=[],tmp:=[],ctS_:=rp m,yB_:=acc }.k_⟩
    (some ⟨some .revYsHdr,(m',none),{ st with inp:=rest,cR_:=[],tmp:=[],ctS_:=[],yB_:=(encB ys).reverse++acc }.k_⟩)
    (2 * (s.length - rest.length)+3 * m+1))
 | 0,s,acc,ys,rest,st,v,htb=>by
  simp only [tBk_,osI,Prod.mk.injEq] at htb
  rcases htb with ⟨rfl,rfl⟩
  refine ⟨v.1,⟨eMo (eSt ?_) (by omega)⟩⟩
  simp only [sE,TM2.step,eP,stepAux,ES.s15,ES.u15]
  rfl
 | m+1,s,acc,ys,rest,st,v,htb=>by
  simp only [tBk_] at htb
  cases hsc : scB [] s with
  | none=>simp [hsc] at htb
  | some p =>
   rcases p with ⟨yi,r1⟩;simp only [hsc] at htb
   cases htb' : tBk_ m r1 with
   | none=>simp [htb'] at htb
   | some q =>
    rcases q with ⟨ys',r2⟩;simp only [htb',osI,Prod.mk.injEq] at htb
    rcases htb with ⟨rfl,rfl⟩
    have ⟨hl1,_⟩ := scBL hsc;simp only [lN_,nZ_] at hl1
    have ⟨_,hlr⟩ := takeBlocks_length htb'
    have hstep : sE ⟨some .trialReadYs,v,{ st with inp:=s,cR_:=[],tmp:=[],ctS_:=rp (m+1),yB_:=acc }.k_⟩ =
      some ⟨some .scan,(6,none),{ st with inp:=s,cR_:=[],tmp:=[],ctS_:=rp m,yB_:=acc }.k_⟩ := by
     simp only [sE,TM2.step,eP,stepAux,ES.s15,rS_,hC_,tC_,iS_,cT_,ES.u15]
    have hc1:=hscanSome s [] yi r1 { st with tmp:=[],ctS_:=rp m,yB_:=acc } 6 none hsc
    have hc2:=hrevYi yi.reverse [] { st with inp:=r1,ctS_:=rp m,yB_:=acc } (6,some false)
    simp only [rR_,aN_,lR_] at hc2
    have hc3:=hencYi yi acc { st with inp:=r1,cR_:=[],ctS_:=rp m } (6,none)
    let acc1:=(delimit yi).reverse++acc
    obtain ⟨m',⟨hrec⟩⟩ := htrialReadYsSome m r1 acc1 ys' r2 st (6,none) htb'
    have hacc : (encB ys').reverse++acc1=(encB (yi::ys')).reverse++acc:=by
     simp [acc1,encodeBlocks_cons]
    rw [hacc] at hrec
    refine ⟨m',⟨eCh (eST hstep (eAp (eAp hc1 hc2) hc3)) hrec ?_⟩⟩
    simp only [lN_,nZ_];omega
lemma htrialReadYsNone :
   ∀ (m : ℕ) (s acc : List Bool) (st : ES) (v : ExpVar),
     tBk_ m s=none →
     ∃ (v' : ExpVar) (st' : ES),
       st'.inp=[] ∧ st'.oR_=st.oR_ ∧ st'.out=st.out ∧
       dC_ st'.k_ 14 ≤ dC_ { st with cR_:=[],tmp:=[],ctS_:=rp m,yB_:=acc }.k_ 14+s.length ∧
       Nonempty (EvT sE
         ⟨some .trialReadYs,v,{ st with inp:=s,cR_:=[],tmp:=[],ctS_:=rp m,yB_:=acc }.k_⟩
         (some ⟨some (.drain 0),v',st'.k_⟩)
         (2 * s.length+3 * m+4))
 | 0,s,acc,st,v,htb=>by simp [tBk_] at htb
 | m+1,s,acc,st,v,htb=>by
   have hstep : sE ⟨some .trialReadYs,v,{ st with inp:=s,cR_:=[],tmp:=[],ctS_:=rp (m+1),yB_:=acc }.k_⟩ =
       some ⟨some .scan,(6,none),{ st with inp:=s,cR_:=[],tmp:=[],ctS_:=rp m,yB_:=acc }.k_⟩ := by
     simp only [sE,TM2.step,eP,stepAux,ES.s15,rS_,hC_,tC_,iS_,cT_,ES.u15]
   simp only [tBk_] at htb
   cases hsc : scB [] s with
   | none =>
     obtain ⟨acc',hlen,⟨hsn⟩⟩ := hscanNone s [] { st with tmp:=[],ctS_:=rp m,yB_:=acc } 6 none hsc
     refine ⟨(6,none),{ st with inp:=[],cR_:=acc',tmp:=[],ctS_:=rp m,yB_:=acc },rfl,rfl,rfl,?_,
       ⟨eMo (eST hstep hsn) (by omega)⟩⟩
     simp only [drainCost_eq,lN_,lP_] at hlen ⊢;omega
   | some p =>
     rcases p with ⟨yi,r1⟩;simp only [hsc] at htb
     have ⟨hl1,_⟩ := scBL hsc;simp only [lN_,nZ_] at hl1
     have hc1:=hscanSome s [] yi r1 { st with tmp:=[],ctS_:=rp m,yB_:=acc } 6 none hsc
     have hc2:=hrevYi yi.reverse [] { st with inp:=r1,ctS_:=rp m,yB_:=acc } (6,some false)
     simp only [rR_,aN_,lR_] at hc2
     have hc3:=hencYi yi acc { st with inp:=r1,cR_:=[],ctS_:=rp m } (6,none)
     let acc1:=(delimit yi).reverse++acc
     cases htb' : tBk_ m r1 with
     | some q=>simp [htb'] at htb
     | none =>
       obtain ⟨v',st',hi,ho1,ho2,hdc,⟨hrec⟩⟩ := htrialReadYsNone m r1 acc1 st (6,none) htb'
       refine ⟨v',st',hi,ho1,ho2,?_,
         ⟨eCh (eST hstep (eAp (eAp hc1 hc2) hc3)) hrec ?_⟩⟩
       · simp only [drainCost_eq,acc1,lA_,lR_,lDl,lP_,lN_] at hdc ⊢;omega
       · simp only [lN_,nZ_];omega
lemma expandBlocks_length (B ℓ n cn : ℕ) (y rg : List Bool)
  (hℓ : ℓ ≤ B) (hn : n ≤ B) (hcn : cn ≤ B) (hy : (delimit y).length ≤ 2 * B+1) :
  ∀ (after befRev : List (List Bool)) (skip : ℕ),
   (encB (befRev.reverse++after)).length ≤ B →
   skip+after.length * ℓ ≤ B * B →
   (exB_ ℓ y n cn rg skip befRev after).length ≤ after.length * (2 * (B * B)+10 * B+10)
 | [],_,_,_,_=>by simp [exB_]
 | yi::rest,befRev,skip,hys,hsk=>by
  simp only [exB_,lA_,encB,mC_,mN_,
   List.flatten_cons,List.flatten_nil,aN_,lDl,lP_,
   List.length_take]
  have hys' : (encB ((yi::befRev).reverse++rest)).length ≤ B:=by
   simpa [aA_] using hys
  have hsk' : skip + ℓ + rest.length * ℓ ≤ B * B:=by
   simp only [lC_] at hsk;nlinarith
  have hrec:=expandBlocks_length B ℓ n cn y rg hℓ hn hcn hy rest (yi::befRev) (skip + ℓ) hys' hsk'
  have hmid : (encB (befRev.reverse++y::rest)).length ≤ B+(2 * B+1):=by
   have h1 : (encB (befRev.reverse++yi::rest)).length =
     (encB befRev.reverse).length+(delimit yi).length+(encB rest).length:=by
    simp [encodeBlocks_append,encodeBlocks_cons];omega
   have h2 : (encB (befRev.reverse++y::rest)).length =
     (encB befRev.reverse).length+(delimit y).length+(encB rest).length:=by
    simp [encodeBlocks_append,encodeBlocks_cons];omega
   omega
  have hskip : skip ≤ B * B:=by omega
  have hstep : 2 * skip+1+(2 * n+1+(2 * (encB (befRev.reverse++y::rest)).length+1+(2 * min cn rg.length+1))) ≤
    2 * (B * B)+10 * B+10:=by
   have hmin : min cn rg.length ≤ B:=le_trans (Nat.min_le_left _ _) hcn
   omega
  have hmul : (yi::rest).length * (2 * (B * B)+10 * B+10) =
    (2 * (B * B)+10 * B+10)+rest.length * (2 * (B * B)+10 * B+10):=by
   simp [Nat.succ_mul];omega
  dsimp only [encB] at hstep
  omega
lemma hiLoop (B ℓ n cn : ℕ) (y rg : List Bool)
  (hℓ : ℓ ≤ B) (hn : n ≤ B) (hcn : cn ≤ B) (hy : (delimit y).length ≤ 2 * B+1) :
  ∀ (after befRev : List (List Bool)) (skip : ℕ) (acc : List Bool) (st : ES) (v : ExpVar),
   st.eS_=rep ℓ true → st.yD_=delimit y → st.gS_=rg →
   st.nS_=rp n → st.cN_=rp cn →
   st.curY=[] → st.tmp=[] → st.ctS_=[] →
   (encB (befRev.reverse++after)).length ≤ B →
   skip+after.length * ℓ ≤ B * B →
   Nonempty (EvT sE
    ⟨some .iLoop,v,{ st with yA_:=encB after,yB_:=(encB befRev.reverse).reverse,skS_:=rp skip,oR_:=acc }.k_⟩
    (some ⟨some .pairLoop,(v.1,none),{ st with yA_:=encB (befRev.reverse++after),yB_:=[],skS_:=[],nS_:=[],cN_:=[],oR_:=(exB_ ℓ y n cn rg skip befRev after).reverse++acc }.k_⟩)
    (after.length * (2 * (B * B)+20 * B+30)+(B * B+3 * B+6)))
 | [],befRev,skip,acc,st,v,_,_,_,hnStk,hcnStk,_,_,_,hys,hsk=>by
  have hs : sE ⟨some .iLoop,v,{ st with yA_:=[],yB_:=(encB befRev.reverse).reverse,skS_:=rp skip,oR_:=acc }.k_⟩ =
    some ⟨some .drainSkip,(v.1,none),{ st with yA_:=[],yB_:=(encB befRev.reverse).reverse,skS_:=rp skip,oR_:=acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s7,hN_,iN_,cF_]
  have h1:=hdrainSkip skip { st with yA_:=[],yB_:=(encB befRev.reverse).reverse,oR_:=acc } (v.1,none)
  have h2:=hdrainPairN n { st with yA_:=[],yB_:=(encB befRev.reverse).reverse,skS_:=[],oR_:=acc } (v.1,none)
  have h2' : { st with yA_:=[],yB_:=(encB befRev.reverse).reverse,skS_:=[],nS_:=rp n,oR_:=acc } =
    { st with yA_:=[],yB_:=(encB befRev.reverse).reverse,skS_:=[],oR_:=acc }:=by cases st;simp_all
  rw [h2'] at h2
  have h3:=hdrainPairCN cn { st with yA_:=[],yB_:=(encB befRev.reverse).reverse,skS_:=[],nS_:=[],oR_:=acc } (v.1,none)
  have h3' : { st with yA_:=[],yB_:=(encB befRev.reverse).reverse,skS_:=[],nS_:=[],cN_:=rp cn,oR_:=acc } =
    { st with yA_:=[],yB_:=(encB befRev.reverse).reverse,skS_:=[],nS_:=[],oR_:=acc }:=by cases st;simp_all
  rw [h3'] at h3
  have h4:=hrevBefToAfter (encB befRev.reverse).reverse [] { st with skS_:=[],nS_:=[],cN_:=[],oR_:=acc } (v.1,none)
  simp only [rR_,aN_,lR_] at h4
  simp only [aN_,exB_,rN_,nA_,lN_,Nat.zero_mul,Nat.zero_add] at hys hsk ⊢
  exact ⟨eCh (eST hs (eAp (eAp h1 h2) h3)) h4 (by omega)⟩
 | yi::rest,befRev,skip,acc,st,v,hEll,hY,hRG,hnStk,hcnStk,hCur,hTmp,hCnt,hys,hsk=>by
  have hlen_split : (encB (befRev.reverse++yi::rest)).length =
    (encB befRev.reverse).length+(delimit yi).length+(encB rest).length:=by
   simp [encodeBlocks_append,encodeBlocks_cons];omega
  have hdel_yi : (delimit yi).length=2 * yi.length+1:=lDl yi
  have hne : delimit yi ≠ []:=delimit_ne_nil yi
  obtain ⟨hd,tl,hhd⟩ := List.exists_cons_of_ne_nil hne
  have hs : sE ⟨some .iLoop,v,{ st with yA_:=encB (yi::rest),yB_:=(encB befRev.reverse).reverse,skS_:=rp skip,oR_:=acc }.k_⟩ =
    some ⟨some .popCurY,(v.1,some hd),{ st with yA_:=encB (yi::rest),yB_:=(encB befRev.reverse).reverse,skS_:=rp skip,oR_:=acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s7,encodeBlocks_cons,hhd,cA_,hC_,iS_,cT_]
  let st1 : ES:={ st with yB_:=(encB befRev.reverse).reverse,skS_:=rp skip,oR_:=acc }
  have hp1:=hpopCurY yi (encB rest) [] st1 (v.1,some hd)
  have hst1_tmp : { st1 with yA_:=delimit yi++encB rest,tmp:=[] } =
    { st with yA_:=encB (yi::rest),yB_:=(encB befRev.reverse).reverse,skS_:=rp skip,oR_:=acc }:=by
   cases st;simp_all [st1,encodeBlocks_cons]
  rw [hst1_tmp] at hp1
  simp only [aN_] at hp1
  have hp2:=hrevCurY (delimit yi).reverse [] { st1 with yA_:=encB rest } (v.1,some false)
  have hst2_cur : { st1 with yA_:=encB rest,tmp:=(delimit yi).reverse,curY:=[] } =
    { st1 with yA_:=encB rest,tmp:=(delimit yi).reverse }:=by cases st;simp_all [st1]
  rw [hst2_cur] at hp2
  simp only [rR_,aN_,lR_] at hp2
  let st2 : ES:={ st1 with yA_:=encB rest,curY:=delimit yi,tmp:=[] }
  have hp3:=hemitSkip skip 0 acc st2 (v.1,none)
  have hp4:=hrestSkip skip 0 { st2 with oR_:=(delimit (rp skip)).reverse++acc } (v.1,none)
  simp only [add_zero,rZ_] at hp3 hp4
  let acc1:=(delimit (rp skip)).reverse++acc
  have hp5:=hemitN n 0 acc1 st2 (v.1,none)
  have hp6:=hrestN n 0 { st2 with oR_:=(delimit (rp n)).reverse++acc1 } (v.1,none)
  simp only [add_zero,rZ_] at hp5 hp6
  have hst2_n : { st2 with nS_:=rp n,tmp:=[],oR_:=acc1 }={ st2 with oR_:=acc1 }:=by cases st;simp_all [st2,st1]
  rw [hst2_n] at hp5
  let acc2:=(delimit (rp n)).reverse++acc1
  have hst2_n1 : { st2 with nS_:=[],tmp:=rp n,oR_:=acc2 }={ { st2 with oR_:=acc2 } with tmp:=rp n,nS_:=[] }:=rfl
  have hst2_n2 : { { st2 with oR_:=acc2 } with tmp:=[],nS_:=rp n }={ st2 with oR_:=acc2 }:=by cases st;simp_all [st2,st1]
  rw [hst2_n1] at hp5;rw [hst2_n2] at hp6
  have hp7:=hrevBefToTmp (encB befRev.reverse).reverse [] { st2 with oR_:=acc2 } (v.1,none)
  simp only [rR_,aN_,lR_] at hp7
  have hp8:=hemitBef (encB befRev.reverse) [] acc2 st2 (v.1,none)
  simp only [aN_] at hp8
  let acc3:=(delBody (encB befRev.reverse)).reverse++acc2
  have hp9:=hemitYDel (delimit y) [] acc3 st2 (v.1,none)
  have hst2_y : { st2 with yD_:=delimit y,tmp:=[],oR_:=acc3 }={ st2 with oR_:=acc3 }:=by cases st;simp_all [st2,st1]
  rw [hst2_y] at hp9
  simp only [aN_] at hp9
  let acc4:=(delBody (delimit y)).reverse++acc3
  have hp10:=hrestYDel (delimit y).reverse [] { st2 with oR_:=acc4 } (v.1,none)
  simp only [rR_,aN_,lR_] at hp10
  have hst2_y1 : { st2 with yD_:=[],tmp:=(delimit y).reverse,oR_:=acc4 }={ { st2 with oR_:=acc4 } with tmp:=(delimit y).reverse,yD_:=[] }:=rfl
  have hst2_y2 : { { st2 with oR_:=acc4 } with tmp:=[],yD_:=delimit y }={ st2 with oR_:=acc4 }:=by cases st;simp_all [st2,st1]
  rw [hst2_y1] at hp9;rw [hst2_y2] at hp10
  have hp11:=hemitAfter (encB rest) [] acc4 st2 (v.1,none)
  simp only [aN_] at hp11
  let acc5:=(delimit (encB rest)).reverse++acc4
  have hp12:=hrestAfter (encB rest).reverse [] { st2 with oR_:=acc5 } (v.1,none)
  simp only [rR_,aN_,lR_] at hp12
  have hst2_a1 : { st2 with yA_:=[],tmp:=(encB rest).reverse,oR_:=acc5 }={ { st2 with oR_:=acc5 } with tmp:=(encB rest).reverse,yA_:=[] }:=rfl
  have hst2_a2 : { { st2 with oR_:=acc5 } with tmp:=[],yA_:=encB rest }={ st2 with oR_:=acc5 }:=by cases st;simp_all [st2,st1]
  rw [hst2_a1] at hp11;rw [hst2_a2] at hp12
  have hp13:=hemitRG cn rg [] acc5 0 st2 (v.1,none)
  simp only [add_zero,rZ_,rN_,nA_,lN_,Nat.mul_zero] at hp13
  have hst2_rg : { st2 with cN_:=rp cn,ctS_:=[],gS_:=rg,tmp:=[],oR_:=acc5 }={ st2 with oR_:=acc5 }:=by cases st;simp_all [st2,st1]
  rw [hst2_rg] at hp13
  let acc6:=(delimit (rg.take cn)).reverse++acc5
  have hst2_rg2 : { st2 with cN_:=rp cn,ctS_:=[],gS_:=rg,tmp:=[],oR_:=acc6 }={ st2 with oR_:=acc6 }:=by cases st;simp_all [st2,st1]
  rw [hst2_rg2] at hp13
  have hp14:=hpushCurToBef (delimit yi) (encB befRev.reverse).reverse { st2 with oR_:=acc6 } (v.1,none)
  have hbef' : (delimit yi).reverse++(encB befRev.reverse).reverse=(encB (yi::befRev).reverse).reverse:=by
   simp [encodeBlocks_append,encodeBlocks_cons,encodeBlocks_nil]
  rw [hbef'] at hp14
  let st3 : ES:={ st2 with curY:=[],yB_:=(encB (yi::befRev).reverse).reverse,oR_:=acc6 }
  have hp15:=haddEllToSkip ℓ 0 skip st3 (v.1,none)
  have hst3_e : { st3 with eS_:=rep ℓ true,tmp:=[],skS_:=rp skip }=st3:=by
   cases st;simp_all [st3,st2,st1]
  simp only [add_zero,rZ_] at hp15
  rw [hst3_e] at hp15
  have hp16:=hrestEllSkip ℓ 0 { st3 with eS_:=[],skS_:=rp (ℓ + skip) } (v.1,none)
  simp only [add_zero,rZ_] at hp16
  have hst3_fin : { st3 with tmp:=[],eS_:=rep ℓ true,skS_:=rp (ℓ + skip) } =
    { st with yA_:=encB rest,yB_:=(encB (yi::befRev).reverse).reverse,skS_:=rp (skip + ℓ),oR_:=acc6 }:=by
   cases st;simp_all [st3,st2,st1,Nat.add_comm]
  rw [hst3_fin] at hp16
  have hys' : (encB ((yi::befRev).reverse++rest)).length ≤ B:=by simpa [aA_] using hys
  have hsk' : skip + ℓ + rest.length * ℓ ≤ B * B:=by simp only [lC_] at hsk;nlinarith
  obtain ⟨hrec⟩ := hiLoop B ℓ n cn y rg hℓ hn hcn hy rest (yi::befRev) (skip + ℓ) acc6 st (v.1,none)
   hEll hY hRG hnStk hcnStk hCur hTmp hCnt hys' hsk'
  have hout_eq : (exB_ ℓ y n cn rg (skip + ℓ) (yi::befRev) rest).reverse++acc6 =
    (exB_ ℓ y n cn rg skip befRev (yi::rest)).reverse++acc:=by
   have hmid : acc5=(delimit (encB (befRev.reverse++y::rest))).reverse++acc2:=by
    simp only [acc5,acc4,acc3]
    rw [delBody_triple_rev]
    simp [encodeBlocks_append,encodeBlocks_cons]
   simp only [acc6,hmid,acc2,acc1,exB_,encodeBlocks_cons,encodeBlocks_nil,aN_,
    rA_,aA_]
  have hys_fin : encB ((yi::befRev).reverse++rest)=encB (befRev.reverse++yi::rest):=by
   simp
  rw [hout_eq,hys_fin] at hrec
  have hch1:=eST hs (eAp (eAp hp1 hp2) (eAp hp3 hp4))
  have hch2:=eAp (eAp hp5 hp6) (eAp hp7 hp8)
  have hch3:=eAp (eAp hp9 hp10) (eAp hp11 hp12)
  have hch4:=eAp (eAp hp13 hp14) (eAp hp15 hp16)
  refine ⟨eCh (eAp (eAp hch1 hch2) (eAp hch3 hch4)) hrec ?_⟩
  have hskip_le : skip ≤ B * B:=by omega
  have hmul : (yi::rest).length * (2 * (B * B)+20 * B+30) =
    (2 * (B * B)+20 * B+30)+rest.length * (2 * (B * B)+20 * B+30):=by
   simp [Nat.succ_mul];omega
  omega
lemma expandPairs_length (B ℓ : ℕ) (y rg : List Bool) (ys : List (List Bool))
  (hℓ : ℓ ≤ B) (hy : (delimit y).length ≤ 2 * B+1) (hys : (encB ys).length ≤ B) (hyl : ys.length ≤ B) :
  ∀ (ps : List (ℕ × ℕ)),(∀ p ∈ ps,p.1 ≤ B ∧ p.2 ≤ B) →
   (exP_ ℓ y ys rg ps).length ≤ ps.length * B * (2 * (B * B)+10 * B+10)
 | [],_=>by simp [exP_]
 | (n,cn)::ps,hps=>by
  simp only [exP_,lA_]
  have ⟨hn,hcn⟩ := hps (n,cn) (by simp)
  have h1:=expandBlocks_length B ℓ n cn y rg hℓ hn hcn hy ys [] 0 (by simpa using hys) (by nlinarith)
  have h1' : ys.length * (2 * (B * B)+10 * B+10) ≤ B * (2 * (B * B)+10 * B+10):=Nat.mul_le_mul_right _ hyl
  have h2:=expandPairs_length B ℓ y rg ys hℓ hy hys hyl ps (fun p hp=>hps p (by simp [hp]))
  have hmul : ((n,cn)::ps).length * B * (2 * (B * B)+10 * B+10) =
    B * (2 * (B * B)+10 * B+10)+ps.length * B * (2 * (B * B)+10 * B+10):=by
   simp [Nat.succ_mul];ring
  omega
lemma hpairLoop (B ℓ : ℕ) (y rg : List Bool) (ys : List (List Bool))
  (hℓ : ℓ ≤ B) (hy : (delimit y).length ≤ 2 * B+1)
  (hys : (encB ys).length ≤ B) (hyl : ys.length ≤ B) (hrg : rg.length ≤ B) :
  ∀ (ps psDone : List (ℕ × ℕ)) (acc : List Bool) (st : ES) (v : ExpVar),
   st.eS_=rep ℓ true → st.yD_=delimit y → st.gS_=rg →
   st.yA_=encB ys → st.yB_=[] → st.curY=[] →
   st.nS_=[] → st.cN_=[] → st.skS_=[] → st.tmp=[] → st.ctS_=[] →
   (pE_ (psDone.reverse++ps)).length ≤ B →
   Nonempty (EvT sE
    ⟨some .pairLoop,v,{ st with pB_:=pE_ ps,pSv_:=(pE_ psDone.reverse).reverse,oR_:=acc }.k_⟩
    (some ⟨some .startTrial,(v.1,none),{ st with pB_:=pE_ (psDone.reverse++ps),pSv_:=[],yA_:=[],gS_:=[],oR_:=(exP_ ℓ y ys rg ps).reverse++acc }.k_⟩)
    (ps.length * (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10)+(3 * B+4)))
 | [],psDone,acc,st,v,_,_,hRG,hYs,_,_,_,_,_,_,_,hplen=>by
  have hs : sE ⟨some .pairLoop,v,{ st with pB_:=[],pSv_:=(pE_ psDone.reverse).reverse,oR_:=acc }.k_⟩ =
    some ⟨some .restPairsBuf,(v.1,none),{ st with pB_:=[],pSv_:=(pE_ psDone.reverse).reverse,oR_:=acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s5,hN_,iN_,cF_]
  have h1:=hrestPairsBuf (pE_ psDone.reverse).reverse [] { st with oR_:=acc } (v.1,none)
  simp only [rR_,aN_,lR_] at h1
  have h2:=hdrainTrialYs (encB ys) { st with pB_:=pE_ psDone.reverse,pSv_:=[],oR_:=acc } (v.1,none)
  have h2' : { st with pB_:=pE_ psDone.reverse,pSv_:=[],oR_:=acc,yA_:=encB ys } =
    { st with pB_:=pE_ psDone.reverse,pSv_:=[],oR_:=acc }:=by cases st;simp_all
  rw [h2'] at h2
  have h3:=hdrainTrialRG rg { st with pB_:=pE_ psDone.reverse,pSv_:=[],yA_:=[],oR_:=acc } (v.1,none)
  have h3' : { st with pB_:=pE_ psDone.reverse,pSv_:=[],yA_:=[],oR_:=acc,gS_:=rg } =
    { st with pB_:=pE_ psDone.reverse,pSv_:=[],yA_:=[],oR_:=acc }:=by cases st;simp_all
  rw [h3'] at h3
  simp only [pairsEnc_nil,aN_,exP_,rN_,nA_,lN_,Nat.zero_mul,Nat.zero_add] at hplen ⊢
  exact ⟨eCh (eST hs (eAp h1 h2)) h3 (by omega)⟩
 | (n,cn)::ps,psDone,acc,st,v,hEll,hY,hRG,hYs,hBef,hCur,hN,hCN,hSk,hTmp,hCnt,hplen=>by
  have hmem : (n,cn) ∈ psDone.reverse++(n,cn)::ps:=by simp
  have ⟨hn1,hcn1⟩ := pairsEnc_mem_le hmem
  have hn : n ≤ B:=le_trans hn1 hplen
  have hcn : cn ≤ B:=le_trans hcn1 hplen
  have hne : delimit (rp n) ≠ []:=delimit_ne_nil _
  obtain ⟨hd,tl,hhd⟩ := List.exists_cons_of_ne_nil hne
  have hs : sE ⟨some .pairLoop,v,{ st with pB_:=pE_ ((n,cn)::ps),pSv_:=(pE_ psDone.reverse).reverse,oR_:=acc }.k_⟩ =
    some ⟨some .readPairN,(v.1,some hd),{ st with pB_:=pE_ ((n,cn)::ps),pSv_:=(pE_ psDone.reverse).reverse,oR_:=acc }.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux,ES.s5,pairsEnc_cons,hhd,cA_,hC_,iS_,cT_]
  have h1:=hreadPairN n 0 (delimit (rp cn)++pE_ ps) (pE_ psDone.reverse).reverse { st with oR_:=acc } (v.1,some hd)
  simp only [add_zero,rZ_] at h1
  have h1_in : { { st with oR_:=acc } with pB_:=delimit (rp n)++(delimit (rp cn)++pE_ ps),pSv_:=(pE_ psDone.reverse).reverse,nS_:=[] }={ st with pB_:=pE_ ((n,cn)::ps),pSv_:=(pE_ psDone.reverse).reverse,oR_:=acc }:=by
   cases st;simp_all [pairsEnc_cons]
  rw [h1_in] at h1
  let ps1:=(delimit (rp n)).reverse++(pE_ psDone.reverse).reverse
  have h2:=hreadPairCN cn 0 (pE_ ps) ps1 { st with nS_:=rp n,oR_:=acc } (v.1,some false)
  simp only [add_zero,rZ_] at h2
  have h2_in : { { st with nS_:=rp n,oR_:=acc } with pB_:=delimit (rp cn)++pE_ ps,pSv_:=ps1,cN_:=[] }={ { st with oR_:=acc } with pB_:=delimit (rp cn)++pE_ ps,pSv_:=ps1,nS_:=rp n }:=by
   cases st;simp_all
  rw [h2_in] at h2
  let ps2:=(delimit (rp cn)).reverse++ps1
  have hps2 : ps2=(pE_ ((n,cn)::psDone).reverse).reverse:=by
   simp [ps2,ps1,pairsEnc_append,pairsEnc_cons,pairsEnc_nil]
  let stI : ES:={ st with pB_:=pE_ ps,pSv_:=ps2,nS_:=rp n,cN_:=rp cn }
  obtain ⟨h3⟩ := hiLoop B ℓ n cn y rg hℓ hn hcn hy ys [] 0 acc stI (v.1,some false)
   hEll hY hRG rfl rfl hCur hTmp hCnt (by simpa using hys) (by nlinarith)
  have h3_in : { stI with yA_:=encB ys,yB_:=(encB ([] : List (List Bool)).reverse).reverse,skS_:=rp 0,oR_:=acc }={ { st with nS_:=rp n,oR_:=acc } with pB_:=pE_ ps,pSv_:=ps2,cN_:=rp cn }:=by
   cases st;simp_all [stI,encodeBlocks_nil]
  rw [h3_in] at h3
  let acc1:=(exB_ ℓ y n cn rg 0 [] ys).reverse++acc
  have h3_out : { stI with yA_:=encB (([] : List (List Bool)).reverse++ys),yB_:=[],skS_:=[],nS_:=[],cN_:=[],oR_:=acc1 } =
    { st with pB_:=pE_ ps,pSv_:=(pE_ ((n,cn)::psDone).reverse).reverse,oR_:=acc1 }:=by
   cases st;simp_all [stI]
  rw [h3_out] at h3
  have hplen' : (pE_ (((n,cn)::psDone).reverse++ps)).length ≤ B:=by simpa [aA_] using hplen
  obtain ⟨hrec⟩ := hpairLoop B ℓ y rg ys hℓ hy hys hyl hrg ps ((n,cn)::psDone) acc1 st (v.1,none)
   hEll hY hRG hYs hBef hCur hN hCN hSk hTmp hCnt hplen'
  have hfin1 : pE_ (((n,cn)::psDone).reverse++ps)=pE_ (psDone.reverse++(n,cn)::ps):=by
   simp
  have hfin2 : (exP_ ℓ y ys rg ps).reverse++acc1=(exP_ ℓ y ys rg ((n,cn)::ps)).reverse++acc:=by
   simp [acc1,exP_]
  rw [hfin1,hfin2] at hrec
  refine ⟨eCh (eST hs (eAp (eAp h1 h2) h3)) hrec ?_⟩
  have hyl_mul : ys.length * (2 * (B * B)+20 * B+30) ≤ B * (2 * (B * B)+20 * B+30):=Nat.mul_le_mul_right _ hyl
  have hmul : ((n,cn)::ps).length * (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10) =
    (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10) +
    ps.length * (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10):=by
   simp [Nat.succ_mul];omega
  omega
lemma hmainLoop (B ℓ t : ℕ) (y : List Bool) (ps : List (ℕ × ℕ))
  (hℓ : ℓ ≤ B) (ht : t ≤ B) (hy : (delimit y).length ≤ 2 * B+1)
  (hpl : ps.length ≤ B) (hpenc : (pE_ ps).length ≤ B) :
  ∀ (s acc : List Bool) (v : ExpVar),
   s.length ≤ B →
   Nonempty (EvT sE
    ⟨some .startTrial,v,(ES.mk s [] (rep ℓ true) (rp t) (delimit y) (pE_ ps) [] [] [] [] [] [] [] [] [] [] acc []).k_⟩
    (some ⟨none,(0,none),(ES.mk [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] (acc.reverse++iEL_ ℓ t y ps s.length s)).k_⟩)
    (s.length * (B * (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10)+B * B * (2 * (B * B)+10 * B+10)+16 * B+25)+acc.length+25 * B+45)):=by
 intro s
 induction hn : s.length using Nat.strongRecOn generalizing s with
 | ind n ih =>
  intro acc v hslen;subst hn
  let st0 : ES:=ES.mk s [] (rep ℓ true) (rp t) (delimit y) (pE_ ps) [] [] [] [] [] [] [] [] [] [] acc []
  have hst : sE ⟨some .startTrial,v,st0.k_⟩ = some ⟨some .copyT,v,st0.k_⟩ := by
   simp only [sE,TM2.step,eP,stepAux]
  have hc1:=hcopyT t 0 0 st0 v
  simp only [add_zero,rZ_] at hc1
  have hc1_in : { st0 with tS_:=rp t,tmp:=[],ctS_:=[] }=st0:=rfl
  rw [hc1_in] at hc1
  have hc2:=hrestT t 0 { st0 with tS_:=[],ctS_:=rp t } (v.1,none)
  simp only [add_zero,rZ_] at hc2
  cases htb : tBk_ t s with
  | none =>
   obtain ⟨v',st',hi,ho1,ho2,hdc,⟨htn⟩⟩ := htrialReadYsNone t s [] st0 (v.1,none) htb
   obtain ⟨hdh⟩ := hdrainHalt st' v' hi ho2
   have hloop : iEL_ ℓ t y ps s.length s=[]:=by cases hs_len : s.length <;> simp [iEL_,htb]
   have ho1' : st'.oR_=acc:=ho1
   rw [ho1'] at hdh
   rw [hloop,aN_]
   refine ⟨eCh (eST hst (eAp (eAp hc1 hc2) htn)) hdh ?_⟩
   simp only [drainCost_eq,st0,lN_,lP_] at hdc ⊢;omega
  | some p1 =>
   rcases p1 with ⟨ys,r1⟩
   have ⟨hyl,hrl1⟩ := takeBlocks_length htb
   obtain ⟨m1,⟨hts⟩⟩ := htrialReadYsSome t s [] ys r1 st0 (v.1,none) htb
   simp only [aN_] at hts
   have hr1:=hrevYsHdr (encB ys).reverse [] { st0 with inp:=r1 } (m1,none)
   simp only [rR_,aN_,lR_] at hr1
   cases hsc : scB [] r1 with
   | none =>
    obtain ⟨acc',hlen,⟨hsn⟩⟩ := hscanNone r1 [] { st0 with yA_:=encB ys } 7 none hsc
    let stF : ES:={ st0 with inp:=[],cR_:=acc',yA_:=encB ys }
    obtain ⟨hdh⟩ := hdrainHalt stF (7,none) rfl rfl
    have hloop : iEL_ ℓ t y ps s.length s=[]:=by cases hs_len : s.length <;> simp [iEL_,htb,hsc]
    rw [hloop,aN_]
    refine ⟨eCh (eST hst (eAp (eAp (eAp hc1 hc2) (eAp hts hr1)) hsn)) hdh ?_⟩
    simp only [drainCost_eq,stF,st0,lN_,lP_] at hlen ⊢;omega
   | some p2 =>
    rcases p2 with ⟨rg,r2⟩
    have ⟨hlrg,_⟩ := scBL hsc;simp only [lN_,nZ_] at hlrg
    have hsc1:=hscanSome r1 [] rg r2 { st0 with yA_:=encB ys } 7 none hsc
    have hrrg:=hrevRG rg.reverse [] { st0 with inp:=r2,yA_:=encB ys } (7,some false)
    simp only [rR_,aN_,lR_] at hrrg
    let stP : ES:={ st0 with inp:=r2,yA_:=encB ys,gS_:=rg }
    obtain ⟨hploop⟩ := hpairLoop B ℓ y rg ys hℓ hy (by omega) (by omega) (by omega)
     ps [] acc stP (7,none) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simpa using hpenc)
    simp only [rN_,nA_,pairsEnc_nil,rN_] at hploop
    have hploop_in : { stP with pB_:=pE_ ps,pSv_:=[],oR_:=acc }=stP:=rfl
    rw [hploop_in] at hploop
    let acc1:=(exP_ ℓ y ys rg ps).reverse++acc
    have hploop_out : { stP with pB_:=pE_ ps,pSv_:=[],yA_:=[],gS_:=[],oR_:=acc1 } =
      ES.mk r2 [] (rep ℓ true) (rp t) (delimit y) (pE_ ps) [] [] [] [] [] [] [] [] [] [] acc1 []:=rfl
    rw [hploop_out] at hploop
    obtain ⟨hrec⟩ := ih r2.length (by omega) r2 rfl acc1 (7,none) (by omega)
    have hloop_eq : acc.reverse++iEL_ ℓ t y ps s.length s =
      acc1.reverse++iEL_ ℓ t y ps r2.length r2:=by
     let m:=s.length - 1
     have hm : s.length=m+1:=by omega
     rw [hm,iEL_,htb];dsimp only;rw [hsc];dsimp only
     rw [invExpandLoop_eq_of_ge ℓ t y ps r2 m r2.length (by omega) le_rfl]
     simp [acc1]
    rw [hloop_eq]
    have hep_len : (exP_ ℓ y ys rg ps).length ≤ ps.length * B * (2 * (B * B)+10 * B+10) :=
     expandPairs_length B ℓ y rg ys hℓ hy (by omega) (by omega) ps (fun p hp =>
      let ⟨h1,h2⟩ := pairsEnc_mem_le hp;⟨le_trans h1 hpenc,le_trans h2 hpenc⟩)
    have hep_len' : (exP_ ℓ y ys rg ps).length ≤ B * B * (2 * (B * B)+10 * B+10) :=
     le_trans hep_len (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpl))
    have hch:=eST hst (eAp (eAp (eAp hc1 hc2) (eAp hts hr1)) (eAp (eAp hsc1 hrrg) hploop))
    refine ⟨eCh hch hrec ?_⟩
    have hps_mul : ps.length * (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10) ≤
      B * (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10):=Nat.mul_le_mul_right _ hpl
    have hstep_mul : (r2.length+1) * (B * (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10)+B * B * (2 * (B * B)+10 * B+10)+16 * B+25) ≤
      s.length * (B * (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10)+B * B * (2 * (B * B)+10 * B+10)+16 * B+25) :=
     Nat.mul_le_mul_right _ (by omega)
    have hsucc : (r2.length+1) * (B * (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10)+B * B * (2 * (B * B)+10 * B+10)+16 * B+25) =
      r2.length * (B * (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10)+B * B * (2 * (B * B)+10 * B+10)+16 * B+25) +
      (B * (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10)+B * B * (2 * (B * B)+10 * B+10)+16 * B+25):=by ring
    simp only [acc1,lA_,lR_,lN_,nZ_] at ⊢
    omega
lemma tm2_invExpand : Nonempty (TM2ComputableInPolyTime id id iEx_):=by
 let expTM : FinTM2:={
   K:=Fin 18
   k₀ := 0
   k₁ := 17
   Γ := fun _=>Bool
   Λ := EL_
   main := .scan
   σ := ExpVar
   initialState:=(0,none)
   Γk₀Fin:=inferInstanceAs (Fintype Bool)
   m:=eP
 }
 let C : ℕ →+* Polynomial ℕ := Polynomial.C
 let X:=(Polynomial.X : Polynomial ℕ)
 let Tpoly : Polynomial ℕ := C 60 * (X+C 1) ^ 5+C 200
 refine ⟨{
   tm:=expTM
   inputAlphabet:=Equiv.refl Bool
   outputAlphabet:=Equiv.refl Bool
   time:=Tpoly
   outputsFun:=fun s0=>by
     let B:=s0.length
     have hTpoly : 50 * (B+1) ^ 5+200 ≤ Tpoly.eval B:=by
       simp only [Tpoly,C,X,eval_add,eval_mul,eval_pow,eval_C,eval_X]
       omega
     have hbound : B * (B * (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10)+B * B * (2 * (B * B)+10 * B+10)+16 * B+25)+60 * B+150 ≤
         50 * (B+1) ^ 5+200:=by
       have hL : B * (B * (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10)+B * B * (2 * (B * B)+10 * B+10)+16 * B+25)+60 * B+150 =
           4 * B ^ 5+31 * B ^ 4+45 * B ^ 3+26 * B ^ 2+85 * B+150:=by ring
       have hR : 50 * (B+1) ^ 5+200 =
           50 * B ^ 5+250 * B ^ 4+500 * B ^ 3+500 * B ^ 2+250 * B+250:=by ring
       rw [hL,hR];omega
     let stInit : ES:=ES.mk s0 [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] []
     have hall : Nonempty (EvT sE ⟨some .scan,(0,none),stInit.k_⟩
         (some ⟨none,(0,none),(ES.mk [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] (iEx_ s0)).k_⟩)
         (Tpoly.eval B)):=by
       unfold iEx_
       cases hs1 : scB [] s0 with
       | none =>
         dsimp only
         obtain ⟨a',hl,⟨h1⟩⟩ := hscanNone s0 [] stInit 0 none hs1
         obtain ⟨h2⟩ := hdrainHalt { stInit with inp:=[],cR_:=a' } (0,none) rfl rfl
         refine ⟨eCh h1 h2 ?_⟩
         simp only [drainCost_eq,stInit,lN_] at hl ⊢;omega
       | some p1 =>
         rcases p1 with ⟨bEll,r1⟩;dsimp only
         have ⟨hl1,_⟩ := scBL hs1;simp only [lN_,nZ_] at hl1
         have hc1:=hscanSome s0 [] bEll r1 stInit 0 none hs1
         have hc2:=hmoveEll bEll.reverse 0 { stInit with inp:=r1 } (0,some false)
         simp only [add_zero,lR_] at hc2
         let st1 : ES:={ stInit with inp:=r1,eS_:=rp bEll.length }
         cases hs2 : scB [] r1 with
         | none =>
           dsimp only
           obtain ⟨a',hl,⟨h1⟩⟩ := hscanNone r1 [] st1 1 none hs2
           obtain ⟨h2⟩ := hdrainHalt { st1 with inp:=[],cR_:=a' } (1,none) rfl rfl
           refine ⟨eCh (eAp (eAp hc1 hc2) h1) h2 ?_⟩
           simp only [drainCost_eq,st1,stInit,lN_,lP_] at hl ⊢;omega
         | some p2 =>
           rcases p2 with ⟨bT,r2⟩;dsimp only
           have ⟨hl2,_⟩ := scBL hs2;simp only [lN_,nZ_] at hl2
           have hc3:=hscanSome r1 [] bT r2 st1 1 none hs2
           have hc4:=hmoveT bT.reverse 0 { st1 with inp:=r2 } (1,some false)
           simp only [add_zero,lR_] at hc4
           let st2 : ES:={ st1 with inp:=r2,tS_:=rp bT.length }
           cases hs3 : scB [] r2 with
           | none =>
             dsimp only
             obtain ⟨a',hl,⟨h1⟩⟩ := hscanNone r2 [] st2 2 none hs3
             obtain ⟨h2⟩ := hdrainHalt { st2 with inp:=[],cR_:=a' } (2,none) rfl rfl
             refine ⟨eCh (eAp (eAp (eAp hc1 hc2) (eAp hc3 hc4)) h1) h2 ?_⟩
             simp only [drainCost_eq,st2,st1,stInit,lN_,lP_] at hl ⊢;omega
           | some p3 =>
             rcases p3 with ⟨y,r3⟩;dsimp only
             have ⟨hl3,_⟩ := scBL hs3;simp only [lN_,nZ_] at hl3
             have hc5:=hscanSome r2 [] y r3 st2 2 none hs3
             have hsy : sE ⟨some .startBuildY,(2,some false),{ st2 with inp:=r3,cR_:=y.reverse }.k_⟩ =
                 some ⟨some .buildYDel,(2,some false),{ st2 with inp:=r3,cR_:=y.reverse,yD_:=[false] }.k_⟩ := by
               simp only [sE,TM2.step,eP,stepAux,ES.s4,ES.u4];rfl
             have hc6:=hbuildYDel y.reverse [false] { st2 with inp:=r3 } (2,some false)
             simp only [rR_,lR_,← delimit_eq_delBody] at hc6
             let st3 : ES:={ st2 with inp:=r3,yD_:=delimit y }
             cases hs4 : scB [] r3 with
             | none =>
               dsimp only
               obtain ⟨a',hl,⟨h1⟩⟩ := hscanNone r3 [] st3 3 none hs4
               obtain ⟨h2⟩ := hdrainHalt { st3 with inp:=[],cR_:=a' } (3,none) rfl rfl
               refine ⟨eCh (eAp (eAp (eAp hc1 hc2) (eAp hc3 hc4)) (eAp hc5 (eST hsy (eAp hc6 h1)))) h2 ?_⟩
               simp only [drainCost_eq,st3,st2,st1,stInit,lN_,lP_,lDl] at hl ⊢;omega
             | some p4 =>
               rcases p4 with ⟨bD,r4⟩;dsimp only
               have ⟨hl4,_⟩ := scBL hs4;simp only [lN_,nZ_] at hl4
               have hc7:=hscanSome r3 [] bD r4 st3 3 none hs4
               have hc8:=hmoveD bD.reverse 0 { st3 with inp:=r4 } (3,some false)
               simp only [add_zero,lR_] at hc8
               let st4 : ES:={ st3 with inp:=r4 }
               cases htp : tPr_ bD.length r4 with
               | none =>
                 dsimp only
                 obtain ⟨v',st',hi,ho1,ho2,hdc,⟨hpn⟩⟩ := hhdrPairLoopNone bD.length r4 [] st4 (3,none) htp
                 obtain ⟨hdh⟩ := hdrainHalt st' v' hi ho2
                 have ho1' : st'.oR_=[]:=ho1
                 rw [ho1',rN_] at hdh
                 have hpre:=eAp (eAp (eAp hc1 hc2) (eAp hc3 hc4))
                   (eAp (eAp hc5 (eST hsy hc6)) (eAp hc7 hc8))
                 refine ⟨eCh (eAp hpre hpn) hdh ?_⟩
                 simp only [drainCost_eq,st4,st3,st2,st1,stInit,lN_,lP_,lDl] at hdc ⊢;omega
               | some p5 =>
                 rcases p5 with ⟨ps,r5⟩;dsimp only
                 have ⟨hpl,hplen⟩ := takePairs_length htp
                 obtain ⟨m',⟨hps⟩⟩ := hhdrPairLoopSome bD.length r4 [] ps r5 st4 (3,none) htp
                 simp only [aN_] at hps
                 have hrvp:=hrevPairsHdr (pE_ ps).reverse [] { st4 with inp:=r5 } (m',none)
                 simp only [rR_,aN_,lR_] at hrvp
                 let st5 : ES:={ st4 with inp:=r5,pB_:=pE_ ps }
                 have hee1:=hemitHdrEll bEll.length 0 [] st5 (m',none)
                 simp only [add_zero,rZ_,aN_] at hee1
                 let accH1:=(delimit (rp bEll.length)).reverse
                 have hee2:=hrestHdrEll bEll.length 0 { st5 with eS_:=[],oR_:=accH1 } (m',none)
                 simp only [add_zero,rZ_] at hee2
                 have hey1:=hemitHdrY (delimit y) [] accH1 { st5 with oR_:=accH1 } (m',none)
                 simp only [aN_] at hey1
                 let accH2:=(delimit y).reverse++accH1
                 have hey2:=hrestHdrY (delimit y).reverse [] { st5 with yD_:=[],oR_:=accH2 } (m',none)
                 simp only [rR_,aN_,lR_] at hey2
                 have haccH2_rev : accH2.reverse=encB [rp bEll.length,y]:=by
                   simp [accH2,accH1,encB]
                 obtain ⟨hml⟩ := hmainLoop B bEll.length bT.length y ps (by omega) (by omega) (by rw [lDl];omega) (by omega) (by dsimp [pE_];omega) r5 accH2 (m',none) (by omega)
                 rw [haccH2_rev] at hml
                 have hpre1:=eAp (eAp (eAp hc1 hc2) (eAp hc3 hc4))
                   (eAp (eAp hc5 (eST hsy hc6)) (eAp hc7 hc8))
                 have hpre2:=eAp (eAp hps hrvp) (eAp (eAp hee1 hee2) (eAp hey1 hey2))
                 refine ⟨eCh (eAp hpre1 hpre2) hml ?_⟩
                 have haccH2_len : accH2.length=2 * y.length+1+(2 * bEll.length+1):=by
                   simp [accH2,accH1]
                 have hr5_mul : r5.length * (B * (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10)+B * B * (2 * (B * B)+10 * B+10)+16 * B+25) ≤
                     B * (B * (B * (2 * (B * B)+20 * B+30)+B * B+5 * B+10)+B * B * (2 * (B * B)+10 * B+10)+16 * B+25) :=
                   Nat.mul_le_mul_right _ (by omega)
                 simp only [lN_,nZ_,lDl] at ⊢
                 dsimp [pE_] at *
                 omega
     let hrun:=Classical.choice hall
     refine ⟨⟨hrun.steps,?_⟩,?_⟩
     · have hinit : initList expTM (List.map (Equiv.refl Bool).invFun s0)=⟨some .scan,(0,none),stInit.k_⟩ := by
         unfold initList expTM;congr 1;funext x;fin_cases x <;> simp [ES.k_,stInit]
       have hhalt : Option.map (haltList expTM) (some (List.map (Equiv.refl Bool).invFun (iEx_ s0))) =
           some ⟨none,(0,none),(ES.mk [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] (iEx_ s0)).k_⟩ := by
         simp only [mS_];congr 1;unfold haltList expTM;congr 1;funext x;fin_cases x <;> simp [ES.k_]
       exact Eq.trans (congrArg (fun c' => (flip bind sE)^[hrun.steps] (some c')) hinit)
         (Eq.trans hrun.evals_in_steps hhalt.symm)
     · simpa [B] using hrun.steps_le_m
 }⟩
def invRunLoop (inv : ℕ × List Bool × List Bool → List Bool) (ℓ : ℕ) :
  ℕ → List Bool → List Bool
 | 0,_=>[]
 | fuel+1,s =>
  match scB [] s with
  | none=>[]
  | some (bSkip,r1) =>
   match scB [] r1 with
   | none=>[]
   | some (bN,r2) =>
    match scB [] r2 with
    | none=>[]
    | some (gy,r3) =>
     match scB [] r3 with
     | none=>[]
     | some (rg,r4) =>
      delimit (((inv (bN.length,gy,rg)).drop bSkip.length).take ℓ) ++
       invRunLoop inv ℓ fuel r4
lemma invRunLoop_eq_of_ge (inv : ℕ × List Bool × List Bool → List Bool) (ℓ : ℕ) :
  ∀ (s : List Bool) (f₁ f₂ : ℕ),s.length ≤ f₁ → s.length ≤ f₂ →
   invRunLoop inv ℓ f₁ s=invRunLoop inv ℓ f₂ s:=by
 intro s
 induction hn : s.length using Nat.strongRecOn generalizing s with
 | ind n ih =>
  intro f₁ f₂ h1 h2;subst hn
  cases hs1 : scB [] s with
  | none=>cases f₁ <;> cases f₂ <;> simp [invRunLoop,hs1]
  | some p1 =>
   rcases p1 with ⟨bSkip,r1⟩
   have ⟨hl1,_⟩ := scBL hs1;simp only [lN_,nZ_] at hl1
   cases f₁ with
   | zero=>omega
   | succ f₁' =>
    cases f₂ with
    | zero=>omega
    | succ f₂' =>
     simp only [invRunLoop,hs1]
     cases hs2 : scB [] r1 with
     | none=>simp
     | some p2 =>
      rcases p2 with ⟨bN,r2⟩
      have ⟨hl2,_⟩ := scBL hs2;simp only [lN_,nZ_] at hl2
      cases hs3 : scB [] r2 with
      | none=>simp [hs3]
      | some p3 =>
       rcases p3 with ⟨gy,r3⟩
       have ⟨hl3,_⟩ := scBL hs3;simp only [lN_,nZ_] at hl3
       cases hs4 : scB [] r3 with
       | none=>simp [hs3,hs4]
       | some p4 =>
        rcases p4 with ⟨rg,r4⟩
        have ⟨hl4,_⟩ := scBL hs4;simp only [lN_,nZ_] at hl4
        simp only [hs3,hs4];congr 1
        exact ih r4.length (by omega) r4 rfl f₁' f₂' (by omega) (by omega)
def iRn_ (inv : ℕ × List Bool × List Bool → List Bool) (s : List Bool) : List Bool :=
 match scB [] s with
 | none=>[]
 | some (bEll,r1) =>
  match scB [] r1 with
  | none=>[]
  | some (y,r2) =>
   delimit y++invRunLoop inv bEll.length r2.length r2
lemma invRunLoop_encodeBlocks (inv : ℕ × List Bool × List Bool → List Bool) (ℓ : ℕ)
   (qs : List (ℕ × ℕ × List Bool × List Bool)) :
   let enc:=encB (qs.flatMap fun q=>[rp q.1,rp q.2.1,q.2.2.1,q.2.2.2])
   invRunLoop inv ℓ enc.length enc =
     encB (qs.map fun q=>((inv (q.2.1,q.2.2.1,q.2.2.2)).drop q.1).take ℓ):=by
 induction qs with
 | nil=>rfl
 | cons q rest ih =>
   rcases q with ⟨skip,n,gy,rg⟩
   dsimp only
   let encRest:=encB (rest.flatMap fun q=>[rp q.1,rp q.2.1,q.2.2.1,q.2.2.2])
   let encAll:=encB (rp skip::rp n::gy::rg ::
     rest.flatMap fun q=>[rp q.1,rp q.2.1,q.2.2.1,q.2.2.2])
   change invRunLoop inv ℓ encAll.length encAll=_
   have h1 : scB [] encAll=some (rp skip,encB (rp n::gy::rg ::
       rest.flatMap fun q=>[rp q.1,rp q.2.1,q.2.2.1,q.2.2.2])):=by
     simpa [encAll,encB] using scBD [] (rp skip) _
   have h2 : scB [] (encB (rp n::gy::rg ::
       rest.flatMap fun q=>[rp q.1,rp q.2.1,q.2.2.1,q.2.2.2])) =
       some (rp n,encB (gy::rg ::
       rest.flatMap fun q=>[rp q.1,rp q.2.1,q.2.2.1,q.2.2.2])):=by
     simpa [encB] using scBD [] (rp n) _
   have h3 : scB [] (encB (gy::rg ::
       rest.flatMap fun q=>[rp q.1,rp q.2.1,q.2.2.1,q.2.2.2])) =
       some (gy,encB (rg::rest.flatMap fun q=>[rp q.1,rp q.2.1,q.2.2.1,q.2.2.2])):=by
     simpa [encB] using scBD [] gy _
   have h4 : scB [] (encB (rg::rest.flatMap fun q=>[rp q.1,rp q.2.1,q.2.2.1,q.2.2.2])) =
       some (rg,encRest):=by
     simpa [encRest,encB] using scBD [] rg encRest
   have hlen : encAll.length=(2 * skip+1)+(2 * n+1)+(2 * gy.length+1)+(2 * rg.length+1)+encRest.length:=by
     simp [encAll,encRest,encB];omega
   obtain ⟨m,hm⟩ : ∃ m,encAll.length=m+1:=⟨encAll.length - 1,by omega⟩
   rw [hm,invRunLoop,h1];dsimp only
   rw [h2];dsimp only
   rw [h3];dsimp only
   rw [h4];dsimp only
   rw [lP_,lP_,
     invRunLoop_eq_of_ge inv ℓ encRest m encRest.length (by omega) le_rfl]
   simpa [encRest,encB] using congrArg (delimit (((inv (n,gy,rg)).drop skip).take ℓ) ++ ·) ih
lemma invRun_encodeBlocks (inv : ℕ × List Bool × List Bool → List Bool)
  (ℓ : ℕ) (y : List Bool) (qs : List (ℕ × ℕ × List Bool × List Bool)) :
  iRn_ inv (encB ([rep ℓ true,y] ++
    qs.flatMap fun q=>[rp q.1,rp q.2.1,q.2.2.1,q.2.2.2])) =
   encB (y::qs.map fun q=>((inv (q.2.1,q.2.2.1,q.2.2.2)).drop q.1).take ℓ):=by
 unfold iRn_
 have h1 : scB [] (encB ([rep ℓ true,y] ++
   qs.flatMap fun q=>[rp q.1,rp q.2.1,q.2.2.1,q.2.2.2])) =
   some (rep ℓ true,encB (y::qs.flatMap fun q=>[rp q.1,rp q.2.1,q.2.2.1,q.2.2.2])):=by
  simpa [encB] using scBD [] (rep ℓ true) _
 have h2 : scB [] (encB (y::qs.flatMap fun q=>[rp q.1,rp q.2.1,q.2.2.1,q.2.2.2])) =
   some (y,encB (qs.flatMap fun q=>[rp q.1,rp q.2.1,q.2.2.1,q.2.2.2])):=by
  simpa [encB] using scBD [] y _
 rw [h1];dsimp only;rw [h2];dsimp only
 rw [lP_,invRunLoop_encodeBlocks]
 rfl
inductive RL_
 | scan | moveEll | moveSkip | revToTmp | encY | pushN | pushOpt | revToInv
 | dropSkip | takeEll | drainZ | restEll
 | drainCur | drainEll | drainSkip | drainInvRev | revOut
deriving DecidableEq
def runLabelEquiv : RL_ ≃ Fin 17 where
 toFun
  | .scan=>0 | .moveEll=>1 | .moveSkip=>2 | .revToTmp=>3
  | .encY=>4 | .pushN=>5 | .pushOpt=>6 | .revToInv=>7
  | .dropSkip=>8 | .takeEll=>9 | .drainZ=>10 | .restEll=>11
  | .drainCur=>12 | .drainEll=>13 | .drainSkip=>14 | .drainInvRev=>15 | .revOut=>16
 invFun x:=match x.val with
  | 0 => .scan | 1 => .moveEll | 2 => .moveSkip | 3 => .revToTmp
  | 4 => .encY | 5 => .pushN | 6 => .pushOpt | 7 => .revToInv
  | 8 => .dropSkip | 9 => .takeEll | 10 => .drainZ | 11 => .restEll
  | 12 => .drainCur | 13 => .drainEll | 14 => .drainSkip | 15 => .drainInvRev | _ => .revOut
 left_inv x:=by cases x <;> rfl
 right_inv x:=by fin_cases x <;> rfl
instance : Fintype RL_:=Fintype.ofEquiv (Fin 17) runLabelEquiv.symm
abbrev runCtrlΓ : Fin 8 → Type
 | ⟨5,_⟩ => Option Bool
 | _=>Bool
structure RS where
 inp : List Bool
 cR_ : List Bool
 eS_ : List Bool
 ellTmp : List Bool
 skS_ : List Bool
 iR_ : List (Option Bool)
 oR_ : List Bool
 out : List Bool
def RS.k_ (st : RS) : ∀ k : Fin 8,List (runCtrlΓ k)
 | ⟨0,_⟩ => st.inp
 | ⟨1,_⟩ => st.cR_
 | ⟨2,_⟩ => st.eS_
 | ⟨3,_⟩ => st.ellTmp
 | ⟨4,_⟩ => st.skS_
 | ⟨5,_⟩ => st.iR_
 | ⟨6,_⟩ => st.oR_
 | ⟨7,_⟩ => st.out
lemma RS.u0 (st : RS) (v : List Bool) : update st.k_ 0 v={ st with inp:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma RS.u1 (st : RS) (v : List Bool) : update st.k_ 1 v={ st with cR_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma RS.u2 (st : RS) (v : List Bool) : update st.k_ 2 v={ st with eS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma RS.u3 (st : RS) (v : List Bool) : update st.k_ 3 v={ st with ellTmp:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma RS.u4 (st : RS) (v : List Bool) : update st.k_ 4 v={ st with skS_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma RS.u5 (st : RS) (v : List (Option Bool)) : update st.k_ 5 v={ st with iR_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma RS.u6 (st : RS) (v : List Bool) : update st.k_ 6 v={ st with oR_:=v }.k_:=by funext k;fin_cases k <;> rfl
lemma RS.u7 (st : RS) (v : List Bool) : update st.k_ 7 v={ st with out:=v }.k_:=by funext k;fin_cases k <;> rfl
abbrev RunCtrlVar:=Fin 6 × Option (Option Bool)
def runAfterScan : Fin 6 → RL_
 | ⟨0,_⟩ => .moveEll
 | ⟨1,_⟩ => .revToTmp
 | ⟨2,_⟩ => .moveSkip
 | ⟨3,_⟩ => .pushN
 | ⟨4,_⟩ => .revToTmp
 | ⟨5,_⟩ => .revToTmp
lemma tm2_invRun {inv : ℕ × List Bool × List Bool → List Bool}
  (hinv : TM2ComputableInPolyTime yaoEnc id inv) :
  Nonempty (TM2ComputableInPolyTime id id (iRn_ inv)):=by
 let qI0:=hinv.tm.initialState
 let _ : DecidableEq hinv.tm.K:=hinv.tm.kDecidableEq
 let _ : Fintype hinv.tm.K:=hinv.tm.kFin
 let _ : Fintype hinv.tm.Λ := hinv.tm.ΛFin
 let _ : Fintype hinv.tm.σ := hinv.tm.σFin
 let _ : Fintype (hinv.tm.Γ hinv.tm.k₀):=hinv.tm.Γk₀Fin
 let prog : RL_ ⊕ hinv.tm.Λ →
   TM2.Stmt (sumΓ runCtrlΓ hinv.tm.Γ) (RL_ ⊕ hinv.tm.Λ) (RunCtrlVar × hinv.tm.σ)
  | inl .scan =>
   pop (inl 0) (fun s o=>((s.1.1,o.map some),s.2)) <|
    branch (fun s=>s.1.2 == some (some true))
     (pop (inl 0) (fun s o=>((s.1.1,o.map some),s.2)) <|
      branch (fun s=>s.1.2.isSome)
       (push (inl 1) (fun s=>(s.1.2.getD none).getD false)<|goto (fun _=>inl .scan))
       (goto (fun _=>inl .drainCur)))
     (branch (fun s=>s.1.2 == some (some false))
      (goto (fun s=>inl (runAfterScan s.1.1)))
      (goto (fun _=>inl .drainCur)))
  | inl .moveEll =>
   pop (inl 1) (fun s o=>((s.1.1,o.map some),s.2)) <|
    branch (fun s=>s.1.2.isSome)
     (push (inl 2) (fun _=>true)<|goto (fun _=>inl .moveEll))
     (load (fun s=>((1,none),s.2))<|goto (fun _=>inl .scan))
  | inl .moveSkip =>
   pop (inl 1) (fun s o=>((s.1.1,o.map some),s.2)) <|
    branch (fun s=>s.1.2.isSome)
     (push (inl 4) (fun _=>true)<|goto (fun _=>inl .moveSkip))
     (load (fun s=>((3,none),s.2))<|goto (fun _=>inl .scan))
  | inl .revToTmp =>
   pop (inl 1) (fun s o=>((s.1.1,o.map some),s.2)) <|
    branch (fun s=>s.1.2.isSome)
     (push (inl 3) (fun s=>(s.1.2.getD none).getD false)<|goto (fun _=>inl .revToTmp))
     (branch (fun s=>s.1.1 == 1)
      (goto (fun _=>inl .encY))
      (goto (fun _=>inl .pushOpt)))
  | inl .encY =>
   pop (inl 3) (fun s o=>((s.1.1,o.map some),s.2)) <|
    branch (fun s=>s.1.2.isSome)
     (push (inl 6) (fun _=>true) <|
      push (inl 6) (fun s=>(s.1.2.getD none).getD false)<|goto (fun _=>inl .encY))
     (push (inl 6) (fun _=>false)<|load (fun s=>((2,none),s.2))<|goto (fun _=>inl .scan))
  | inl .pushN =>
   pop (inl 1) (fun s o=>((s.1.1,o.map some),s.2)) <|
    branch (fun s=>s.1.2.isSome)
     (push (inl 5) (fun _=>some true)<|goto (fun _=>inl .pushN))
     (push (inl 5) (fun _=>none)<|load (fun s=>((4,none),s.2))<|goto (fun _=>inl .scan))
  | inl .pushOpt =>
   pop (inl 3) (fun s o=>((s.1.1,o.map some),s.2)) <|
    branch (fun s=>s.1.2.isSome)
     (push (inl 5) (fun s=>s.1.2.getD none)<|goto (fun _=>inl .pushOpt))
     (branch (fun s=>s.1.1 == 4)
      (push (inl 5) (fun _=>none)<|load (fun s=>((5,none),s.2))<|goto (fun _=>inl .scan))
      (goto (fun _=>inl .revToInv)))
  | inl .revToInv =>
   pop (inl 5) (fun s o=>((s.1.1,o),s.2)) <|
    branch (fun s=>s.1.2.isSome)
     (push (inr hinv.tm.k₀) (fun s=>hinv.inputAlphabet.invFun (s.1.2.getD none)) <|
      goto (fun _=>inl .revToInv))
     (load (fun s=>((0,none),s.2))<|goto (fun _=>inr hinv.tm.main))
  | inl .dropSkip =>
   pop (inl 4) (fun s o=>((s.1.1,o.map some),s.2)) <|
    branch (fun s=>s.1.2.isSome)
     (pop (inr hinv.tm.k₁) (fun s _=>s)<|goto (fun _=>inl .dropSkip))
     (goto (fun _=>inl .takeEll))
  | inl .takeEll =>
   pop (inl 2) (fun s o=>((s.1.1,o.map some),s.2)) <|
    branch (fun s=>s.1.2.isSome)
     (push (inl 3) (fun _=>true) <|
      pop (inr hinv.tm.k₁) (fun s o=>((s.1.1,(o.map hinv.outputAlphabet).map some),s.2)) <|
       branch (fun s=>s.1.2.isSome)
        (push (inl 6) (fun _=>true) <|
         push (inl 6) (fun s=>(s.1.2.getD none).getD false)<|goto (fun _=>inl .takeEll))
        (push (inl 6) (fun _=>false)<|goto (fun _=>inl .drainZ)))
     (push (inl 6) (fun _=>false)<|goto (fun _=>inl .drainZ))
  | inl .drainZ =>
   pop (inr hinv.tm.k₁) (fun s o=>((s.1.1,(o.map hinv.outputAlphabet).map some),s.2)) <|
    branch (fun s=>s.1.2.isSome) (goto (fun _=>inl .drainZ)) (goto (fun _=>inl .restEll))
  | inl .restEll =>
   pop (inl 3) (fun s o=>((s.1.1,o.map some),s.2)) <|
    branch (fun s=>s.1.2.isSome)
     (push (inl 2) (fun _=>true)<|goto (fun _=>inl .restEll))
     (load (fun s=>((2,none),s.2))<|goto (fun _=>inl .scan))
  | inl .drainCur =>
   pop (inl 1) (fun s o=>((s.1.1,o.map some),s.2)) <|
    branch (fun s=>s.1.2.isSome) (goto (fun _=>inl .drainCur)) (goto (fun _=>inl .drainEll))
  | inl .drainEll =>
   pop (inl 2) (fun s o=>((s.1.1,o.map some),s.2)) <|
    branch (fun s=>s.1.2.isSome) (goto (fun _=>inl .drainEll)) (goto (fun _=>inl .drainSkip))
  | inl .drainSkip =>
   pop (inl 4) (fun s o=>((s.1.1,o.map some),s.2)) <|
    branch (fun s=>s.1.2.isSome) (goto (fun _=>inl .drainSkip)) (goto (fun _=>inl .drainInvRev))
  | inl .drainInvRev =>
   pop (inl 5) (fun s o=>((s.1.1,o),s.2)) <|
    branch (fun s=>s.1.2.isSome) (goto (fun _=>inl .drainInvRev))
     (load (fun s=>((0,none),s.2))<|goto (fun _=>inl .revOut))
  | inl .revOut =>
   pop (inl 6) (fun s o=>((s.1.1,o.map some),s.2)) <|
    branch (fun s=>s.1.2.isSome)
     (push (inl 7) (fun s=>(s.1.2.getD none).getD false)<|goto (fun _=>inl .revOut))
     (load (fun s=>((0,none),s.2)) halt)
  | inr l=>lSt inr (inl .dropSkip) (hinv.tm.m l)
 let P3 : Polynomial ℕ := Polynomial.C 3 * Polynomial.X+Polynomial.C 2
 let Tpoly : Polynomial ℕ :=
  (Polynomial.X+Polynomial.C 1) *
   (hinv.time.comp P3+(oBP hinv).comp P3+Polynomial.C 20 * Polynomial.X+Polynomial.C 30) +
  Polynomial.C 10
 refine ⟨{
  tm:={
   K:=Fin 8 ⊕ hinv.tm.K,k₀ := inl 0,k₁ := inl 7,
   Γ := sumΓ runCtrlΓ hinv.tm.Γ,Γk₀Fin:=inferInstanceAs (Fintype Bool),
   Λ := RL_ ⊕ hinv.tm.Λ,
   main:=inl .scan,σ := RunCtrlVar × hinv.tm.σ,
   initialState:=((0,none),qI0),m:=prog
  }
  inputAlphabet:=Equiv.refl Bool
  outputAlphabet:=Equiv.refl Bool
  time:=Tpoly
  outputsFun:=fun s0=>by
   let sR:=TM2.step prog
   let nSb : ∀ k : hinv.tm.K,List (hinv.tm.Γ k):=fun _=>[]
   have hrevOut : ∀ (oR_ acc : List Bool) (v : RunCtrlVar),
     EvT sR
      ⟨some (inl .revOut),(v,qI0),cS (RS.mk [] [] [] [] [] [] oR_ acc).k_ nSb⟩
      (some ⟨none,((0,none),qI0),cS (RS.mk [] [] [] [] [] [] [] (oR_.reverse++acc)).k_ nSb⟩)
      (oR_.length+1):=by
    intro oR_;induction oR_ with
    | nil =>
     intro acc v
     simpa using eSt (by simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,
      hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [uCI,RS.u6])
    | cons x xs ih =>
     intro acc v
     have hs : sR ⟨some (inl .revOut),(v,qI0),cS (RS.mk [] [] [] [] [] [] (x::xs) acc).k_ nSb⟩ =
       some ⟨some (inl .revOut),((v.1,some (some x)),qI0),cS (RS.mk [] [] [] [] [] [] xs (x::acc)).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,
       tC_,mS_,iS_,cT_,gD_,osI]
      congr 1;rw [uCI,RS.u6,uCI,RS.u7];rfl
     have hr : (x::xs).reverse++acc=xs.reverse++(x::acc):=by simp
     rw [hr];exact eMo (eST hs (ih (x::acc) (v.1,some (some x)))) (by simp)
   have hdrainInv : ∀ (iR_ : List (Option Bool)) (oR_ : List Bool) (v : RunCtrlVar),
     EvT sR
      ⟨some (inl .drainInvRev),(v,qI0),cS (RS.mk [] [] [] [] [] iR_ oR_ []).k_ nSb⟩
      (some ⟨some (inl .revOut),((0,none),qI0),cS (RS.mk [] [] [] [] [] [] oR_ []).k_ nSb⟩)
      (iR_.length+1):=by
    intro iR_;induction iR_ with
    | nil =>
     intro oR_ v
     exact eSt (by simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,
      hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,RS.u5])
    | cons x xs ih =>
     intro oR_ v
     have hs : sR ⟨some (inl .drainInvRev),(v,qI0),cS (RS.mk [] [] [] [] [] (x::xs) oR_ []).k_ nSb⟩ =
       some ⟨some (inl .drainInvRev),((v.1,some x),qI0),cS (RS.mk [] [] [] [] [] xs oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,
       tC_,iS_,cT_,osI]
      congr 1;rw [uCI,RS.u5]
     exact eMo (eST hs (ih oR_ (v.1,some x))) (by simp)
   have hdrainSkip : ∀ (sk : List Bool) (iR_ : List (Option Bool)) (oR_ : List Bool) (v : RunCtrlVar),
     EvT sR
      ⟨some (inl .drainSkip),(v,qI0),cS (RS.mk [] [] [] [] sk iR_ oR_ []).k_ nSb⟩
      (some ⟨some (inl .drainInvRev),((v.1,none),qI0),cS (RS.mk [] [] [] [] [] iR_ oR_ []).k_ nSb⟩)
      (sk.length+1):=by
    intro sk;induction sk with
    | nil =>
     intro iR_ oR_ v
     exact eSt (by simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,
      hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [uCI,RS.u4])
    | cons x xs ih =>
     intro iR_ oR_ v
     have hs : sR ⟨some (inl .drainSkip),(v,qI0),cS (RS.mk [] [] [] [] (x::xs) iR_ oR_ []).k_ nSb⟩ =
       some ⟨some (inl .drainSkip),((v.1,some (some x)),qI0),cS (RS.mk [] [] [] [] xs iR_ oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,
       tC_,mS_,iS_,cT_,osI]
      congr 1;rw [uCI,RS.u4]
     exact eMo (eST hs (ih iR_ oR_ (v.1,some (some x)))) (by simp)
   have hdrainEll : ∀ (el sk : List Bool) (iR_ : List (Option Bool)) (oR_ : List Bool) (v : RunCtrlVar),
     EvT sR
      ⟨some (inl .drainEll),(v,qI0),cS (RS.mk [] [] el [] sk iR_ oR_ []).k_ nSb⟩
      (some ⟨some (inl .drainSkip),((v.1,none),qI0),cS (RS.mk [] [] [] [] sk iR_ oR_ []).k_ nSb⟩)
      (el.length+1):=by
    intro el;induction el with
    | nil =>
     intro sk iR_ oR_ v
     exact eSt (by simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,
      hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [uCI,RS.u2])
    | cons x xs ih =>
     intro sk iR_ oR_ v
     have hs : sR ⟨some (inl .drainEll),(v,qI0),cS (RS.mk [] [] (x::xs) [] sk iR_ oR_ []).k_ nSb⟩ =
       some ⟨some (inl .drainEll),((v.1,some (some x)),qI0),cS (RS.mk [] [] xs [] sk iR_ oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,
       tC_,mS_,iS_,cT_,osI]
      congr 1;rw [uCI,RS.u2]
     exact eMo (eST hs (ih sk iR_ oR_ (v.1,some (some x)))) (by simp)
   have hdrainCur : ∀ (cur el sk : List Bool) (iR_ : List (Option Bool)) (oR_ : List Bool) (v : RunCtrlVar),
     EvT sR
      ⟨some (inl .drainCur),(v,qI0),cS (RS.mk [] cur el [] sk iR_ oR_ []).k_ nSb⟩
      (some ⟨some (inl .revOut),((0,none),qI0),cS (RS.mk [] [] [] [] [] [] oR_ []).k_ nSb⟩)
      (cur.length+el.length+sk.length+iR_.length+4):=by
    intro cur;induction cur with
    | nil =>
     intro el sk iR_ oR_ v
     have hs : sR ⟨some (inl .drainCur),(v,qI0),cS (RS.mk [] [] el [] sk iR_ oR_ []).k_ nSb⟩ =
       some ⟨some (inl .drainEll),((v.1,none),qI0),cS (RS.mk [] [] el [] sk iR_ oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hN_,
       tN_,m0_,iN_,cF_,osI]
      congr 1;rw [uCI,RS.u1]
     exact eCh (eST hs (hdrainEll el sk iR_ oR_ (v.1,none)))
      (eAp (hdrainSkip sk iR_ oR_ (v.1,none)) (hdrainInv iR_ oR_ (v.1,none))) (by simp;omega)
    | cons x xs ih =>
     intro el sk iR_ oR_ v
     have hs : sR ⟨some (inl .drainCur),(v,qI0),cS (RS.mk [] (x::xs) el [] sk iR_ oR_ []).k_ nSb⟩ =
       some ⟨some (inl .drainCur),((v.1,some (some x)),qI0),cS (RS.mk [] xs el [] sk iR_ oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,
       tC_,mS_,iS_,cT_,osI]
      congr 1;rw [uCI,RS.u1]
     exact eMo (eST hs (ih el sk iR_ oR_ (v.1,some (some x)))) (by simp)
   have hscanSome : ∀ (s acc blk rest el sk : List Bool) (iR_ : List (Option Bool))
     (oR_ : List Bool) (v : RunCtrlVar),
     scB acc s=some (blk,rest) →
     EvT sR
      ⟨some (inl .scan),(v,qI0),cS (RS.mk s acc el [] sk iR_ oR_ []).k_ nSb⟩
      (some ⟨some (inl (runAfterScan v.1)),((v.1,some (some false)),qI0),
       cS (RS.mk rest blk.reverse el [] sk iR_ oR_ []).k_ nSb⟩)
      (blk.length - acc.length+1):=by
    intro s;induction hn : s.length using Nat.strongRecOn generalizing s with
    | ind n ih =>
     intro acc blk rest el sk iR_ oR_ v h;subst hn
     cases s with
     | nil=>simp [scB] at h
     | cons a t =>
      cases a with
      | false =>
       simp only [scB,osI,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩
       have hs : sR ⟨some (inl .scan),(v,qI0),cS (RS.mk (false::t) acc el [] sk iR_ oR_ []).k_ nSb⟩ =
         some ⟨some (inl (runAfterScan v.1)),((v.1,some (some false)),qI0),
          cS (RS.mk t acc el [] sk iR_ oR_ []).k_ nSb⟩ := by
        simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,tC_,mS_,osI]
        have hf1 : (some (some false) == some (some true))=false:=rfl
        have hf2 : (some (some false) == some (some false))=true:=rfl
        rw [hf1,hf2];simp only [cF_,cT_];congr 1;rw [uCI,RS.u0]
       simpa using eSt hs
      | true =>
       cases t with
       | nil=>simp [scB] at h
       | cons x rest' =>
        simp only [scB] at h;have ⟨_,hle⟩ := scBL h;simp only [lC_] at hle
        have hs : sR ⟨some (inl .scan),(v,qI0),cS (RS.mk (true::x::rest') acc el [] sk iR_ oR_ []).k_ nSb⟩ =
          some ⟨some (inl .scan),((v.1,some (some x)),qI0),
           cS (RS.mk rest' (x::acc) el [] sk iR_ oR_ []).k_ nSb⟩ := by
         simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,tC_,mS_,bT_,cT_,osI]
         rw [uCI,RS.u0]
         simp only [cS,RS.k_,hC_,tC_,mS_,iS_,cT_,gD_]
         congr 1;rw [uCI,RS.u0,uCI,RS.u1];rfl
        exact eMo (eST hs (ih rest'.length (by simp) rest' rfl (x::acc) blk rest el sk iR_ oR_ (v.1,some (some x)) h))
         (by simp only [lC_];omega)
   have hscanNone : ∀ (s acc el sk : List Bool) (iR_ : List (Option Bool))
     (oR_ : List Bool) (v : RunCtrlVar),
     scB acc s=none →
     EvT sR
      ⟨some (inl .scan),(v,qI0),cS (RS.mk s acc el [] sk iR_ oR_ []).k_ nSb⟩
      (some ⟨some (inl .revOut),((0,none),qI0),
       cS (RS.mk [] [] [] [] [] [] oR_ []).k_ nSb⟩)
      (s.length+acc.length+el.length+sk.length+iR_.length+5):=by
    intro s;induction hn : s.length using Nat.strongRecOn generalizing s with
    | ind n ih =>
     intro acc el sk iR_ oR_ v h;subst hn
     cases s with
     | nil =>
      have hs : sR ⟨some (inl .scan),(v,qI0),cS (RS.mk [] acc el [] sk iR_ oR_ []).k_ nSb⟩ =
        some ⟨some (inl .drainCur),((v.1,none),qI0),cS (RS.mk [] acc el [] sk iR_ oR_ []).k_ nSb⟩ := by
       simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hN_,tN_,m0_,osI]
       have h1 : ((none : Option (Option Bool)) == some (some true))=false:=rfl
       have h2 : ((none : Option (Option Bool)) == some (some false))=false:=rfl
       rw [h1,h2];simp only [cF_];congr 1;rw [uCI,RS.u0]
      exact eMo (eST hs (hdrainCur acc el sk iR_ oR_ (v.1,none))) (by simp)
     | cons a t =>
      cases a with
      | false=>simp [scB] at h
      | true =>
       cases t with
       | nil =>
        have hs : sR ⟨some (inl .scan),(v,qI0),cS (RS.mk [true] acc el [] sk iR_ oR_ []).k_ nSb⟩ =
          some ⟨some (inl .drainCur),((v.1,none),qI0),cS (RS.mk [] acc el [] sk iR_ oR_ []).k_ nSb⟩ := by
         simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,tC_,mS_,bT_,cT_,osI]
         rw [uCI,RS.u0]
         simp only [cS,RS.k_,hN_,tN_,m0_,iN_,cF_]
         rw [uCI,RS.u0]
        exact eMo (eST hs (hdrainCur acc el sk iR_ oR_ (v.1,none))) (by simp)
       | cons x rest' =>
        simp only [scB] at h
        have hs : sR ⟨some (inl .scan),(v,qI0),cS (RS.mk (true::x::rest') acc el [] sk iR_ oR_ []).k_ nSb⟩ =
          some ⟨some (inl .scan),((v.1,some (some x)),qI0),
           cS (RS.mk rest' (x::acc) el [] sk iR_ oR_ []).k_ nSb⟩ := by
         simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,tC_,mS_,bT_,cT_,osI]
         rw [uCI,RS.u0]
         simp only [cS,RS.k_,hC_,tC_,mS_,iS_,cT_,gD_]
         congr 1;rw [uCI,RS.u0,uCI,RS.u1];rfl
        exact eMo (eST hs (ih rest'.length (by simp) rest' rfl (x::acc) el sk iR_ oR_ (v.1,some (some x)) h))
         (by simp only [lC_];omega)
   have hmoveEll : ∀ (inp cur : List Bool) (k : ℕ) (v : RunCtrlVar),
     EvT sR
      ⟨some (inl .moveEll),(v,qI0),cS (RS.mk inp cur (rp k) [] [] [] [] []).k_ nSb⟩
      (some ⟨some (inl .scan),((1,none),qI0),cS (RS.mk inp [] (rp (cur.length+k)) [] [] [] [] []).k_ nSb⟩)
      (cur.length+1):=by
    intro inp cur;induction cur with
    | nil =>
     intro k v
     simpa using eSt (by simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,
      hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [uCI,RS.u1])
    | cons x xs ih =>
     intro k v
     have hs : sR ⟨some (inl .moveEll),(v,qI0),cS (RS.mk inp (x::xs) (rp k) [] [] [] [] []).k_ nSb⟩ =
       some ⟨some (inl .moveEll),((v.1,some (some x)),qI0),cS (RS.mk inp xs (rp (k+1)) [] [] [] [] []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,tC_,mS_,iS_,cT_,osI]
      congr 1;rw [uCI,RS.u1,uCI,RS.u2];simp [cS,RS.k_,rS_]
     have hadd : (x::xs).length+k=xs.length+(k+1):=by simp;omega
     rw [hadd];exact eMo (eST hs (ih (k+1) (v.1,some (some x)))) (by simp)
   have hmoveSkip : ∀ (inp cur el : List Bool) (k : ℕ) (oR_ : List Bool) (v : RunCtrlVar),
     EvT sR
      ⟨some (inl .moveSkip),(v,qI0),cS (RS.mk inp cur el [] (rp k) [] oR_ []).k_ nSb⟩
      (some ⟨some (inl .scan),((3,none),qI0),cS (RS.mk inp [] el [] (rp (cur.length+k)) [] oR_ []).k_ nSb⟩)
      (cur.length+1):=by
    intro inp cur;induction cur with
    | nil =>
     intro el k oR_ v
     simpa using eSt (by simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,
      hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [uCI,RS.u1])
    | cons x xs ih =>
     intro el k oR_ v
     have hs : sR ⟨some (inl .moveSkip),(v,qI0),cS (RS.mk inp (x::xs) el [] (rp k) [] oR_ []).k_ nSb⟩ =
       some ⟨some (inl .moveSkip),((v.1,some (some x)),qI0),cS (RS.mk inp xs el [] (rp (k+1)) [] oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,tC_,mS_,iS_,cT_,osI]
      congr 1;rw [uCI,RS.u1,uCI,RS.u4];simp [cS,RS.k_,rS_]
     have hadd : (x::xs).length+k=xs.length+(k+1):=by simp;omega
     rw [hadd];exact eMo (eST hs (ih el (k+1) oR_ (v.1,some (some x)))) (by simp)
   have hrevToTmp : ∀ (inp cur el tmp sk : List Bool) (iR_ : List (Option Bool)) (oR_ : List Bool) (v : RunCtrlVar),
     EvT sR
      ⟨some (inl .revToTmp),(v,qI0),cS (RS.mk inp cur el tmp sk iR_ oR_ []).k_ nSb⟩
      (some ⟨some (inl (if v.1 == 1 then .encY else .pushOpt)),((v.1,none),qI0),
       cS (RS.mk inp [] el (cur.reverse++tmp) sk iR_ oR_ []).k_ nSb⟩)
      (cur.length+1):=by
    intro inp cur;induction cur with
    | nil =>
     intro el tmp sk iR_ oR_ v
     have hs : sR ⟨some (inl .revToTmp),(v,qI0),cS (RS.mk inp [] el tmp sk iR_ oR_ []).k_ nSb⟩ =
       some ⟨some (inl (if v.1 == 1 then .encY else .pushOpt)),((v.1,none),qI0),
        cS (RS.mk inp [] el tmp sk iR_ oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hN_,tN_,m0_,iN_,cF_]
      cases hb : (v.1 == 1) <;>
       simp only [cT_,cF_,Bool.false_eq_true,↓reduceIte,osI] <;>
       (congr 1;rw [uCI,RS.u1])
     simpa using eSt hs
    | cons x xs ih =>
     intro el tmp sk iR_ oR_ v
     have hs : sR ⟨some (inl .revToTmp),(v,qI0),cS (RS.mk inp (x::xs) el tmp sk iR_ oR_ []).k_ nSb⟩ =
       some ⟨some (inl .revToTmp),((v.1,some (some x)),qI0),cS (RS.mk inp xs el (x::tmp) sk iR_ oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,tC_,mS_,iS_,cT_,gD_,osI]
      congr 1;rw [uCI,RS.u1,uCI,RS.u3];rfl
     have hr : (x::xs).reverse++tmp=xs.reverse++(x::tmp):=by simp
     rw [hr];exact eMo (eST hs (ih el (x::tmp) sk iR_ oR_ (v.1,some (some x)))) (by simp)
   have hencY : ∀ (inp el y oR_ : List Bool) (v : RunCtrlVar),
     EvT sR
      ⟨some (inl .encY),(v,qI0),cS (RS.mk inp [] el y [] [] oR_ []).k_ nSb⟩
      (some ⟨some (inl .scan),((2,none),qI0),cS (RS.mk inp [] el [] [] [] ((delimit y).reverse++oR_) []).k_ nSb⟩)
      (y.length+1):=by
    intro inp el y;induction y with
    | nil =>
     intro oR_ v
     have hs : sR ⟨some (inl .encY),(v,qI0),cS (RS.mk inp [] el [] [] [] oR_ []).k_ nSb⟩ =
       some ⟨some (inl .scan),((2,none),qI0),cS (RS.mk inp [] el [] [] [] (false::oR_) []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hN_,tN_,m0_,iN_,cF_,osI]
      congr 1;rw [uCI,RS.u3,uCI,RS.u6];rfl
     simpa [delimit] using eSt hs
    | cons x xs ih =>
     intro oR_ v
     have hs : sR ⟨some (inl .encY),(v,qI0),cS (RS.mk inp [] el (x::xs) [] [] oR_ []).k_ nSb⟩ =
       some ⟨some (inl .encY),((v.1,some (some x)),qI0),cS (RS.mk inp [] el xs [] [] (x::true::oR_) []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,tC_,mS_,iS_,cT_,gD_,osI]
      congr 1;rw [uCI,RS.u3,uCI,RS.u6,uCI,RS.u6];rfl
     have hr : (delimit (x::xs)).reverse++oR_=(delimit xs).reverse++(x::true::oR_):=by
      rw [dRC,aA_];rfl
     rw [hr];exact eMo (eST hs (ih (x::true::oR_) (v.1,some (some x)))) (by simp)
   have hpushN : ∀ (inp cur el sk : List Bool) (iR_ : List (Option Bool)) (oR_ : List Bool) (v : RunCtrlVar),
     EvT sR
      ⟨some (inl .pushN),(v,qI0),cS (RS.mk inp cur el [] sk iR_ oR_ []).k_ nSb⟩
      (some ⟨some (inl .scan),((4,none),qI0),
       cS (RS.mk inp [] el [] sk (none::rep cur.length (some true)++iR_) oR_ []).k_ nSb⟩)
      (cur.length+1):=by
    intro inp cur;induction cur with
    | nil =>
     intro el sk iR_ oR_ v
     have hs : sR ⟨some (inl .pushN),(v,qI0),cS (RS.mk inp [] el [] sk iR_ oR_ []).k_ nSb⟩ =
       some ⟨some (inl .scan),((4,none),qI0),cS (RS.mk inp [] el [] sk (none::iR_) oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hN_,tN_,m0_,iN_,cF_,osI]
      congr 1;rw [uCI,RS.u1,uCI,RS.u5];rfl
     simpa using eSt hs
    | cons x xs ih =>
     intro el sk iR_ oR_ v
     have hs : sR ⟨some (inl .pushN),(v,qI0),cS (RS.mk inp (x::xs) el [] sk iR_ oR_ []).k_ nSb⟩ =
       some ⟨some (inl .pushN),((v.1,some (some x)),qI0),cS (RS.mk inp xs el [] sk (some true::iR_) oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,tC_,mS_,iS_,cT_,osI]
      congr 1;rw [uCI,RS.u1,uCI,RS.u5];rfl
     have hr : rep (x::xs).length (some true)++iR_=rep xs.length (some true)++(some true::iR_):=by
      simp only [lC_,List.replicate_succ',aA_];rfl
     rw [cA_,hr]
     exact eMo (eST hs (ih el sk (some true::iR_) oR_ (v.1,some (some x)))) (by simp)
   have hpushOpt4 : ∀ (inp el tmp sk : List Bool) (iR_ : List (Option Bool)) (oR_ : List Bool) (o : Option (Option Bool)),
     EvT sR
      ⟨some (inl .pushOpt),((4,o),qI0),cS (RS.mk inp [] el tmp sk iR_ oR_ []).k_ nSb⟩
      (some ⟨some (inl .scan),((5,none),qI0),
       cS (RS.mk inp [] el [] sk (none::(tmp.map some).reverse++iR_) oR_ []).k_ nSb⟩)
      (tmp.length+1):=by
    intro inp el tmp;induction tmp with
    | nil =>
     intro sk iR_ oR_ o
     have hs : sR ⟨some (inl .pushOpt),((4,o),qI0),cS (RS.mk inp [] el [] sk iR_ oR_ []).k_ nSb⟩ =
       some ⟨some (inl .scan),((5,none),qI0),cS (RS.mk inp [] el [] sk (none::iR_) oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hN_,tN_,m0_,iN_,cF_,bT_,cT_,osI]
      congr 1;rw [uCI,RS.u3,uCI,RS.u5];rfl
     simpa using eSt hs
    | cons x xs ih =>
     intro sk iR_ oR_ o
     have hs : sR ⟨some (inl .pushOpt),((4,o),qI0),cS (RS.mk inp [] el (x::xs) sk iR_ oR_ []).k_ nSb⟩ =
       some ⟨some (inl .pushOpt),((4,some (some x)),qI0),cS (RS.mk inp [] el xs sk (some x::iR_) oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,tC_,mS_,iS_,cT_,gD_,osI]
      congr 1;rw [uCI,RS.u3,uCI,RS.u5];rfl
     have hr : ((x::xs).map some).reverse++iR_=(xs.map some).reverse++(some x::iR_):=by simp
     rw [cA_,hr]
     exact eMo (eST hs (ih sk (some x::iR_) oR_ (some (some x)))) (by simp)
   have hpushOpt5 : ∀ (inp el tmp sk : List Bool) (iR_ : List (Option Bool)) (oR_ : List Bool) (o : Option (Option Bool)),
     EvT sR
      ⟨some (inl .pushOpt),((5,o),qI0),cS (RS.mk inp [] el tmp sk iR_ oR_ []).k_ nSb⟩
      (some ⟨some (inl .revToInv),((5,none),qI0),
       cS (RS.mk inp [] el [] sk ((tmp.map some).reverse++iR_) oR_ []).k_ nSb⟩)
      (tmp.length+1):=by
    intro inp el tmp;induction tmp with
    | nil =>
     intro sk iR_ oR_ o
     have hs : sR ⟨some (inl .pushOpt),((5,o),qI0),cS (RS.mk inp [] el [] sk iR_ oR_ []).k_ nSb⟩ =
       some ⟨some (inl .revToInv),((5,none),qI0),cS (RS.mk inp [] el [] sk iR_ oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hN_,tN_,m0_,iN_,cF_,osI]
      have hne : ((5 : Fin 6) == 4)=false:=rfl
      rw [hne];simp only [cF_];congr 1;rw [uCI,RS.u3]
     simpa using eSt hs
    | cons x xs ih =>
     intro sk iR_ oR_ o
     have hs : sR ⟨some (inl .pushOpt),((5,o),qI0),cS (RS.mk inp [] el (x::xs) sk iR_ oR_ []).k_ nSb⟩ =
       some ⟨some (inl .pushOpt),((5,some (some x)),qI0),cS (RS.mk inp [] el xs sk (some x::iR_) oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,tC_,mS_,iS_,cT_,gD_,osI]
      congr 1;rw [uCI,RS.u3,uCI,RS.u5];rfl
     have hr : ((x::xs).map some).reverse++iR_=(xs.map some).reverse++(some x::iR_):=by simp
     rw [hr];exact eMo (eST hs (ih sk (some x::iR_) oR_ (some (some x)))) (by simp)
   have hrevToInv : ∀ (inp el sk : List Bool) (iR_ acc : List (Option Bool)) (oR_ : List Bool) (v : RunCtrlVar),
     EvT sR
      ⟨some (inl .revToInv),(v,qI0),
       cS (RS.mk inp [] el [] sk iR_ oR_ []).k_ (sSk hinv.tm.k₀ (List.map hinv.inputAlphabet.invFun acc))⟩
      (some ⟨some (inr hinv.tm.main),((0,none),qI0),
       cS (RS.mk inp [] el [] sk [] oR_ []).k_ (sSk hinv.tm.k₀ (List.map hinv.inputAlphabet.invFun (iR_.reverse++acc)))⟩)
      (iR_.length+1):=by
    intro inp el sk iR_;induction iR_ with
    | nil =>
     intro acc oR_ v
     simpa using eSt (by simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,
      hN_,tN_,iN_,cF_,osI];congr 1;rw [uCI,RS.u5])
    | cons x xs ih =>
     intro acc oR_ v
     have hs : sR ⟨some (inl .revToInv),(v,qI0),
       cS (RS.mk inp [] el [] sk (x::xs) oR_ []).k_ (sSk hinv.tm.k₀ (List.map hinv.inputAlphabet.invFun acc))⟩ =
       some ⟨some (inl .revToInv),((v.1,some x),qI0),
        cS (RS.mk inp [] el [] sk xs oR_ []).k_ (sSk hinv.tm.k₀ (List.map hinv.inputAlphabet.invFun (x::acc)))⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hC_,tC_,iS_,cT_,gD_,osI]
      congr 1;rw [uCI,RS.u5,uCR]
      simp only [mC_,cS,singleStk_self,update_singleStk_self]
     have hr : (x::xs).reverse++acc=xs.reverse++(x::acc):=by simp
     rw [hr];exact eMo (eST hs (ih (x::acc) oR_ (v.1,some x))) (by simp)
   have hdropSkip : ∀ (inp el : List Bool) (k : ℕ) (oR_ z : List Bool) (v : RunCtrlVar),
     EvT sR
      ⟨some (inl .dropSkip),(v,qI0),
       cS (RS.mk inp [] el [] (rp k) [] oR_ []).k_ (sSk hinv.tm.k₁ (List.map hinv.outputAlphabet.invFun z))⟩
      (some ⟨some (inl .takeEll),((v.1,none),qI0),
       cS (RS.mk inp [] el [] [] [] oR_ []).k_ (sSk hinv.tm.k₁ (List.map hinv.outputAlphabet.invFun (z.drop k)))⟩)
      (k+1):=by
    intro inp el k;induction k with
    | zero =>
     intro oR_ z v
     simpa using eSt (by simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,
      hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [uCI,RS.u4])
    | succ k ih =>
     intro oR_ z v
     have htail : (List.map hinv.outputAlphabet.invFun z).tail=List.map hinv.outputAlphabet.invFun z.tail:=by cases z <;> rfl
     have hs : sR ⟨some (inl .dropSkip),(v,qI0),
       cS (RS.mk inp [] el [] (rp (k+1)) [] oR_ []).k_ (sSk hinv.tm.k₁ (List.map hinv.outputAlphabet.invFun z))⟩ =
       some ⟨some (inl .dropSkip),((v.1,some (some true)),qI0),
        cS (RS.mk inp [] el [] (rp k) [] oR_ []).k_ (sSk hinv.tm.k₁ (List.map hinv.outputAlphabet.invFun z.tail))⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
      congr 1;rw [uCI,RS.u4,uCR]
      simp only [cS,singleStk_self,htail,update_singleStk_self]
     have hdrop : z.drop (k+1)=z.tail.drop k:=by cases z <;> simp
     rw [hdrop];exact eMo (eST hs (ih oR_ z.tail (v.1,some (some true)))) (by omega)
   have hrestEll : ∀ (inp : List Bool) (m k : ℕ) (oR_ : List Bool) (v : RunCtrlVar),
     EvT sR
      ⟨some (inl .restEll),(v,qI0),cS (RS.mk inp [] (rp k) (rp m) [] [] oR_ []).k_ nSb⟩
      (some ⟨some (inl .scan),((2,none),qI0),cS (RS.mk inp [] (rp (m+k)) [] [] [] oR_ []).k_ nSb⟩)
      (m+1):=by
    intro inp m;induction m with
    | zero =>
     intro k oR_ v
     simpa using eSt (by simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,
      hN_,tN_,m0_,iN_,cF_,osI];congr 1;rw [uCI,RS.u3])
    | succ m ih =>
     intro k oR_ v
     have hs : sR ⟨some (inl .restEll),(v,qI0),cS (RS.mk inp [] (rp k) (rp (m+1)) [] [] oR_ []).k_ nSb⟩ =
       some ⟨some (inl .restEll),((v.1,some (some true)),qI0),cS (RS.mk inp [] (rp (k+1)) (rp m) [] [] oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
      congr 1;rw [uCI,RS.u3,uCI,RS.u2];simp [cS,RS.k_]
     have hadd : m+1+k=m+(k+1):=by omega
     rw [hadd];exact eMo (eST hs (ih (k+1) oR_ (v.1,some (some true)))) (by omega)
   have hdrainZ : ∀ (inp : List Bool) (k m : ℕ) (oR_ z : List Bool) (v : RunCtrlVar),
     EvT sR
      ⟨some (inl .drainZ),(v,qI0),
       cS (RS.mk inp [] (rp k) (rp m) [] [] oR_ []).k_ (sSk hinv.tm.k₁ (List.map hinv.outputAlphabet.invFun z))⟩
      (some ⟨some (inl .restEll),((v.1,none),qI0),
       cS (RS.mk inp [] (rp k) (rp m) [] [] oR_ []).k_ nSb⟩)
      (z.length+1):=by
    intro inp k m oR_ z;induction z with
    | nil =>
     intro v
     have hs : sR ⟨some (inl .drainZ),(v,qI0),
       cS (RS.mk inp [] (rp k) (rp m) [] [] oR_ []).k_ (sSk hinv.tm.k₁ [])⟩ =
       some ⟨some (inl .restEll),((v.1,none),qI0),
        cS (RS.mk inp [] (rp k) (rp m) [] [] oR_ []).k_ nSb⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,singleStk_self,hN_,tN_,m0_,iN_,cF_,osI]
      congr 1;rw [uCR,update_singleStk_self,singleStk_nil]
     exact eSt hs
    | cons x xs ih =>
     intro v
     have hinvx : hinv.outputAlphabet (hinv.outputAlphabet.invFun x)=x:=hinv.outputAlphabet.right_inv x
     have hs : sR ⟨some (inl .drainZ),(v,qI0),
       cS (RS.mk inp [] (rp k) (rp m) [] [] oR_ []).k_ (sSk hinv.tm.k₁ (List.map hinv.outputAlphabet.invFun (x::xs)))⟩ =
       some ⟨some (inl .drainZ),((v.1,some (some x)),qI0),
        cS (RS.mk inp [] (rp k) (rp m) [] [] oR_ []).k_ (sSk hinv.tm.k₁ (List.map hinv.outputAlphabet.invFun xs))⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,singleStk_self,mC_,hC_,tC_,mS_,hinvx,iS_,cT_,osI]
      congr 1;rw [uCR,update_singleStk_self]
     exact eMo (eST hs (ih (v.1,some (some x)))) (by simp)
   have htakeEll : ∀ (inp : List Bool) (k m : ℕ) (oR_ z : List Bool) (v : RunCtrlVar),
     EvT sR
      ⟨some (inl .takeEll),(v,qI0),
       cS (RS.mk inp [] (rp k) (rp m) [] [] oR_ []).k_ (sSk hinv.tm.k₁ (List.map hinv.outputAlphabet.invFun z))⟩
      (some ⟨some (inl .scan),((2,none),qI0),
       cS (RS.mk inp [] (rp (k+m)) [] [] [] ((delimit (z.take k)).reverse++oR_) []).k_ nSb⟩)
      (2 * k+m+z.length+3):=by
    intro inp k;induction k with
    | zero =>
     intro m oR_ z v
     have hs : sR ⟨some (inl .takeEll),(v,qI0),
       cS (RS.mk inp [] [] (rp m) [] [] oR_ []).k_ (sSk hinv.tm.k₁ (List.map hinv.outputAlphabet.invFun z))⟩ =
       some ⟨some (inl .drainZ),((v.1,none),qI0),
        cS (RS.mk inp [] [] (rp m) [] [] (false::oR_) []).k_ (sSk hinv.tm.k₁ (List.map hinv.outputAlphabet.invFun z))⟩ := by
      simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,hN_,tN_,m0_,iN_,cF_,osI]
      congr 1;rw [uCI,RS.u2,uCI,RS.u6];rfl
     have hd:=hdrainZ inp 0 m (false::oR_) z (v.1,none)
     have hr:=hrestEll inp m 0 (false::oR_) (v.1,none)
     simp only [rZ_,add_zero] at hd hr
     simpa [delimit] using eCh (eST hs hd) hr (by omega)
    | succ k ih =>
     intro m oR_ z v
     cases z with
     | nil =>
      have hs : sR ⟨some (inl .takeEll),(v,qI0),
        cS (RS.mk inp [] (rp (k+1)) (rp m) [] [] oR_ []).k_ (sSk hinv.tm.k₁ [])⟩ =
        some ⟨some (inl .drainZ),((v.1,none),qI0),
         cS (RS.mk inp [] (rp k) (rp (m+1)) [] [] (false::oR_) []).k_ nSb⟩ := by
       simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       rw [uCI,RS.u2,uCI,RS.u3]
       simp only [cS,singleStk_self,hN_,tN_,m0_,iN_,cF_]
       congr 1;rw [uCR,update_singleStk_self,singleStk_nil,uCI,RS.u6]
       simp [cS,RS.k_,nSb]
      have hd:=hdrainZ inp k (m+1) (false::oR_) [] (v.1,none)
      simp only [mN_,singleStk_nil] at hd
      have hr:=hrestEll inp (m+1) k (false::oR_) (v.1,none)
      have hadd : m+1+k=k+1+m:=by omega
      rw [hadd] at hr
      simpa [delimit] using eCh (eST hs hd) hr (by simp;omega)
     | cons b zs =>
      have hinvb : hinv.outputAlphabet (hinv.outputAlphabet.invFun b)=b:=hinv.outputAlphabet.right_inv b
      have hs : sR ⟨some (inl .takeEll),(v,qI0),
        cS (RS.mk inp [] (rp (k+1)) (rp m) [] [] oR_ []).k_ (sSk hinv.tm.k₁ (List.map hinv.outputAlphabet.invFun (b::zs)))⟩ =
        some ⟨some (inl .takeEll),((v.1,some (some b)),qI0),
         cS (RS.mk inp [] (rp k) (rp (m+1)) [] [] (b::true::oR_) []).k_ (sSk hinv.tm.k₁ (List.map hinv.outputAlphabet.invFun zs))⟩ := by
       simp only [sR,TM2.step,prog,stepAux,cS,RS.k_,rS_,hC_,tC_,mS_,iS_,cT_,osI]
       rw [uCI,RS.u2,uCI,RS.u3]
       simp only [cS,singleStk_self,mC_,hC_,tC_,mS_,hinvb,iS_,cT_,gD_]
       congr 1;rw [uCR,update_singleStk_self,uCI,RS.u6,uCI,RS.u6]
       simp [cS,RS.k_]
      have hrest:=ih (m+1) (b::true::oR_) zs (v.1,some (some b))
      have hadd : k+(m+1)=k+1+m:=by omega
      have hdel : (delimit ((b::zs).take (k+1))).reverse++oR_ =
        (delimit (zs.take k)).reverse++(b::true::oR_):=by
       simp only [List.take_succ_cons,dRC,aA_];rfl
      rw [hadd] at hrest;rw [hdel]
      exact eMo (eST hs hrest) (by simp;omega)
   let Cq:=hinv.time.eval (3 * s0.length+2)+(oBP hinv).eval (3 * s0.length+2)+18 * s0.length+25
   have hloop : ∀ (s oR_ : List Bool) (ℓ : ℕ) (o : Option (Option Bool)),
     s.length ≤ s0.length → ℓ ≤ s0.length →
     EvT sR
      ⟨some (inl .scan),((2,o),qI0),
       cS (RS.mk s [] (rep ℓ true) [] [] [] oR_ []).k_ nSb⟩
      (some ⟨some (inl .revOut),((0,none),qI0),
       cS (RS.mk [] [] [] [] [] [] ((invRunLoop inv ℓ s.length s).reverse++oR_) []).k_ nSb⟩)
      ((s.length+1) * Cq):=by
    intro s;induction hn : s.length using Nat.strongRecOn generalizing s with
    | ind n ih =>
     intro oR_ ℓ o hs_le hell_le;subst hn
     cases hs1 : scB [] s with
     | none =>
      have hres : invRunLoop inv ℓ s.length s=[]:=by cases h : s.length <;> simp [invRunLoop,hs1]
      rw [hres,rN_,nA_]
      have h1:=hscanNone s [] (rep ℓ true) [] [] oR_ (2,o) hs1
      simp only [lN_,lP_,add_zero] at h1
      have hmul : Cq ≤ (s.length+1) * Cq:=Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      exact eMo h1 (by dsimp [Cq] at *;omega)
     | some p1 =>
      rcases p1 with ⟨bSkip,r1⟩
      have ⟨hl1,_⟩ := scBL hs1;simp only [lN_,nZ_] at hl1
      have h1:=hscanSome s [] bSkip r1 (rep ℓ true) [] [] oR_ (2,o) hs1
      simp only [lN_,nZ_,runAfterScan] at h1
      have h1b:=hmoveSkip r1 bSkip.reverse (rep ℓ true) 0 oR_ (2,some (some false))
      simp only [rZ_,add_zero,lR_] at h1b
      cases hs2 : scB [] r1 with
      | none =>
       have hres : invRunLoop inv ℓ s.length s=[]:=by
        cases h : s.length with
        | zero=>rfl
        | succ m=>simp [invRunLoop,hs1,hs2]
       rw [hres,rN_,nA_]
       have h2:=hscanNone r1 [] (rep ℓ true) (rp bSkip.length) [] oR_ (3,none) hs2
       simp only [lN_,lP_,add_zero] at h2
       have hmul : Cq ≤ (s.length+1) * Cq:=Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
       exact eCh (eAp h1 h1b) h2 (by dsimp [Cq] at *;omega)
      | some p2 =>
       rcases p2 with ⟨bN,r2⟩
       have ⟨hl2,_⟩ := scBL hs2;simp only [lN_,nZ_] at hl2
       have h2:=hscanSome r1 [] bN r2 (rep ℓ true) (rp bSkip.length) [] oR_ (3,none) hs2
       simp only [lN_,nZ_,runAfterScan] at h2
       have h2b:=hpushN r2 bN.reverse (rep ℓ true) (rp bSkip.length) [] oR_ (3,some (some false))
       simp only [lR_,aN_] at h2b
       let inv1 : List (Option Bool):=none::rep bN.length (some true)
       cases hs3 : scB [] r2 with
       | none =>
        have hres : invRunLoop inv ℓ s.length s=[]:=by
         cases h : s.length with
         | zero=>rfl
         | succ m=>simp [invRunLoop,hs1,hs2,hs3]
        rw [hres,rN_,nA_]
        have h3:=hscanNone r2 [] (rep ℓ true) (rp bSkip.length) inv1 oR_ (4,none) hs3
        simp only [lN_,lP_,inv1,lC_] at h3
        have hmul : Cq ≤ (s.length+1) * Cq:=Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        exact eCh (eAp (eAp (eAp h1 h1b) h2) h2b) h3 (by dsimp [Cq] at *;omega)
       | some p3 =>
        rcases p3 with ⟨gy,r3⟩
        have ⟨hl3,_⟩ := scBL hs3;simp only [lN_,nZ_] at hl3
        have h3:=hscanSome r2 [] gy r3 (rep ℓ true) (rp bSkip.length) inv1 oR_ (4,none) hs3
        simp only [lN_,nZ_,runAfterScan] at h3
        have h3b:=hrevToTmp r3 gy.reverse (rep ℓ true) [] (rp bSkip.length) inv1 oR_ (4,some (some false))
        have h4ne1 : ((4 : Fin 6) == 1)=false:=rfl
        simp only [rR_,aN_,lR_,h4ne1,Bool.false_eq_true,↓reduceIte] at h3b
        have h3c:=hpushOpt4 r3 (rep ℓ true) gy (rp bSkip.length) inv1 oR_ none
        let inv2 : List (Option Bool):=none::(gy.map some).reverse++inv1
        cases hs4 : scB [] r3 with
        | none =>
         have hres : invRunLoop inv ℓ s.length s=[]:=by
          cases h : s.length with
          | zero=>rfl
          | succ m=>simp [invRunLoop,hs1,hs2,hs3,hs4]
         rw [hres,rN_,nA_]
         have h4:=hscanNone r3 [] (rep ℓ true) (rp bSkip.length) inv2 oR_ (5,none) hs4
         simp only [lN_,lP_,inv2,inv1,lC_,lA_,lR_,List.length_map] at h4
         have hmul : Cq ≤ (s.length+1) * Cq:=Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
         exact eCh (eAp (eAp (eAp (eAp (eAp (eAp h1 h1b) h2) h2b) h3) h3b) h3c) h4
          (by dsimp [Cq] at *;omega)
        | some p4 =>
         rcases p4 with ⟨rg,r4⟩
         have ⟨hl4,_⟩ := scBL hs4;simp only [lN_,nZ_] at hl4
         have h4:=hscanSome r3 [] rg r4 (rep ℓ true) (rp bSkip.length) inv2 oR_ (5,none) hs4
         simp only [lN_,nZ_,runAfterScan] at h4
         have h4b:=hrevToTmp r4 rg.reverse (rep ℓ true) [] (rp bSkip.length) inv2 oR_ (5,some (some false))
         have h5ne1 : ((5 : Fin 6) == 1)=false:=rfl
         simp only [rR_,aN_,lR_,h5ne1,Bool.false_eq_true,↓reduceIte] at h4b
         have h4c:=hpushOpt5 r4 (rep ℓ true) rg (rp bSkip.length) inv2 oR_ none
         let inv3 : List (Option Bool):=(rg.map some).reverse++inv2
         have hinv3_rev : inv3.reverse=yaoEnc (bN.length,gy,rg):=by
          simp [inv3,inv2,inv1,yaoEnc,List.reverse_replicate]
         have h5:=hrevToInv r4 (rep ℓ true) (rp bSkip.length) inv3 [] oR_ (5,none)
         simp only [aN_,mN_,singleStk_nil,hinv3_rev] at h5
         let z' := inv (bN.length,gy,rg)
         have h6_sub : EvT (TM2.step hinv.tm.m)
           ⟨some hinv.tm.main,qI0,sSk hinv.tm.k₀ (List.map hinv.inputAlphabet.invFun (yaoEnc (bN.length,gy,rg)))⟩
           (some ⟨none,qI0,sSk hinv.tm.k₁ (List.map hinv.outputAlphabet.invFun z')⟩)
           (hinv.time.eval (yaoEnc (bN.length,gy,rg)).length):=by
          have ho:=hinv.outputsFun (bN.length,gy,rg);let st:=ho.steps
          have h : (flip bind hinv.tm.step)^[st] (some (initList hinv.tm (List.map hinv.inputAlphabet.invFun (yaoEnc (bN.length,gy,rg))))) =
            Option.map (haltList hinv.tm) (some (List.map hinv.outputAlphabet.invFun z')):=ho.evals_in_steps
          rw [iLS,mS_,hLS] at h
          exact ⟨⟨st,h⟩,ho.steps_le_m⟩
         have h6:=eLS prog hinv.tm.m inr (inl .dropSkip)
          (fun _=>rfl) (0,none) (RS.mk r4 [] (rep ℓ true) [] (rp bSkip.length) [] oR_ []).k_ h6_sub
         have h7:=hdropSkip r4 (rep ℓ true) bSkip.length oR_ z' (0,none)
         have h8:=htakeEll r4 ℓ 0 oR_ (z'.drop bSkip.length) (0,none)
         simp only [rZ_,add_zero] at h8
         have h9:=ih r4.length (by omega) r4 rfl ((delimit ((z'.drop bSkip.length).take ℓ)).reverse++oR_) ℓ none (by omega) hell_le
         let m:=s.length - 1
         have hm : s.length=m+1:=by omega
         have hres : invRunLoop inv ℓ s.length s =
           delimit ((z'.drop bSkip.length).take ℓ)++invRunLoop inv ℓ r4.length r4:=by
          rw [hm,invRunLoop,hs1];dsimp only
          rw [hs2];dsimp only;rw [hs3];dsimp only;rw [hs4];dsimp only
          congr 1;exact invRunLoop_eq_of_ge inv ℓ r4 m r4.length (by omega) le_rfl
         rw [hres,rA_,aA_]
         have henc_len : (yaoEnc (bN.length,gy,rg)).length ≤ 3 * s0.length+2:=by
          simp [yaoEnc];omega
         have hinv3_len : inv3.length=bN.length+gy.length+rg.length+2:=by
          simp [inv3,inv2,inv1];omega
         have ht_le : hinv.time.eval (yaoEnc (bN.length,gy,rg)).length ≤ hinv.time.eval (3 * s0.length+2) :=
          poly_eval_mono hinv.time henc_len
         have hz_le : z'.length ≤ (oBP hinv).eval (3 * s0.length+2) :=
          (tOL hinv (bN.length,gy,rg)).trans (poly_eval_mono (oBP hinv) henc_len)
         have hdrop_le : (z'.drop bSkip.length).length ≤ z'.length:=by simp
         have hdiff : s.length=(s.length - r4.length)+r4.length:=by omega
         have hpos_diff : 1 ≤ s.length - r4.length:=by omega
         have hdist : (s.length+1) * Cq=(s.length - r4.length) * Cq+(r4.length+1) * Cq:=by
          have : s.length+1=(s.length - r4.length)+(r4.length+1):=by omega
          rw [this,Nat.add_mul]
         have hmul : Cq ≤ (s.length - r4.length) * Cq:=Nat.le_mul_of_pos_left _ hpos_diff
         exact eCh (eAp (eAp (eAp (eAp (eAp
          (eAp (eAp (eAp (eAp (eAp (eAp
          (eAp h1 h1b) h2) h2b) h3) h3b) h3c) h4) h4b) h4c) h5) h6) (eAp h7 h8)) h9
          (by dsimp [Cq] at *;omega)
   have houtLen : ∀ (s : List Bool) (ℓ : ℕ),s.length ≤ s0.length → ℓ ≤ s0.length →
     (invRunLoop inv ℓ s.length s).length ≤ s.length * (2 * s0.length+1):=by
    intro s;induction hn : s.length using Nat.strongRecOn generalizing s with
    | ind n ih =>
     intro ℓ hs_le hell_le;subst hn
     cases hs1 : scB [] s with
     | none =>
      have hres : invRunLoop inv ℓ s.length s=[]:=by cases h : s.length <;> simp [invRunLoop,hs1]
      rw [hres];simp
     | some p1 =>
      rcases p1 with ⟨bSkip,r1⟩
      have ⟨hl1,_⟩ := scBL hs1;simp only [lN_,nZ_] at hl1
      cases hs2 : scB [] r1 with
      | none =>
       have hres : invRunLoop inv ℓ s.length s=[]:=by cases h : s.length <;> simp [invRunLoop,hs1,hs2]
       rw [hres];simp
      | some p2 =>
       rcases p2 with ⟨bN,r2⟩
       have ⟨hl2,_⟩ := scBL hs2;simp only [lN_,nZ_] at hl2
       cases hs3 : scB [] r2 with
       | none =>
        have hres : invRunLoop inv ℓ s.length s=[]:=by cases h : s.length <;> simp [invRunLoop,hs1,hs2,hs3]
        rw [hres];simp
       | some p3 =>
        rcases p3 with ⟨gy,r3⟩
        have ⟨hl3,_⟩ := scBL hs3;simp only [lN_,nZ_] at hl3
        cases hs4 : scB [] r3 with
        | none =>
         have hres : invRunLoop inv ℓ s.length s=[]:=by cases h : s.length <;> simp [invRunLoop,hs1,hs2,hs3,hs4]
         rw [hres];simp
        | some p4 =>
         rcases p4 with ⟨rg,r4⟩
         have ⟨hl4,_⟩ := scBL hs4;simp only [lN_,nZ_] at hl4
         let m:=s.length - 1
         have hm : s.length=m+1:=by omega
         have hres : invRunLoop inv ℓ s.length s =
           delimit (((inv (bN.length,gy,rg)).drop bSkip.length).take ℓ)++invRunLoop inv ℓ r4.length r4:=by
          rw [hm,invRunLoop,hs1];dsimp only;rw [hs2];dsimp only;rw [hs3];dsimp only;rw [hs4];dsimp only
          congr 1;exact invRunLoop_eq_of_ge inv ℓ r4 m r4.length (by omega) le_rfl
         rw [hres,lA_,lDl]
         have htake : (((inv (bN.length,gy,rg)).drop bSkip.length).take ℓ).length ≤ ℓ := List.length_take_le _ _
         have hr4_le:=ih r4.length (by omega) r4 rfl ℓ (by omega) hell_le
         have hpos : 1 ≤ s.length - r4.length:=by omega
         have hmul : 2 * s0.length+1 ≤ (s.length - r4.length) * (2 * s0.length+1) :=
          Nat.le_mul_of_pos_left _ hpos
         have hdist : s.length * (2 * s0.length+1)=(s.length - r4.length) * (2 * s0.length+1)+r4.length * (2 * s0.length+1):=by
          rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
         omega
   have hT : Tpoly.eval s0.length =
     (s0.length+1) * (hinv.time.eval (3 * s0.length+2)+(oBP hinv).eval (3 * s0.length+2)+20 * s0.length+30)+10:=by
    simp [Tpoly,P3,Polynomial.eval_comp]
   have hall : EvT sR
     ⟨some (inl .scan),((0,none),qI0),cS (RS.mk s0 [] [] [] [] [] [] []).k_ nSb⟩
     (some ⟨none,((0,none),qI0),cS (RS.mk [] [] [] [] [] [] [] (iRn_ inv s0)).k_ nSb⟩)
     (Tpoly.eval s0.length):=by
    unfold iRn_
    cases hs1 : scB [] s0 with
    | none =>
     dsimp only
     have h1:=hscanNone s0 [] [] [] [] [] (0,none) hs1
     have h2:=hrevOut [] [] (0,none)
     simp only [lN_,add_zero,rN_,aN_] at h1 h2
     exact eCh h1 h2 (by rw [hT];nlinarith)
    | some p1 =>
     rcases p1 with ⟨bEll,r1⟩
     dsimp only
     have ⟨hl1,_⟩ := scBL hs1;simp only [lN_,nZ_] at hl1
     have h1:=hscanSome s0 [] bEll r1 [] [] [] [] (0,none) hs1
     simp only [lN_,nZ_,runAfterScan] at h1
     have h1b:=hmoveEll r1 bEll.reverse 0 (0,some (some false))
     simp only [rZ_,add_zero,lR_] at h1b
     cases hs2 : scB [] r1 with
     | none =>
      dsimp only
      have h2:=hscanNone r1 [] (rp bEll.length) [] [] [] (1,none) hs2
      have h3:=hrevOut [] [] (0,none)
      simp only [lN_,lP_,add_zero,rN_,aN_] at h2 h3
      exact eCh (eAp (eAp h1 h1b) h2) h3 (by rw [hT];nlinarith)
     | some p2 =>
      rcases p2 with ⟨y,r2⟩
      dsimp only
      have ⟨hl2,_⟩ := scBL hs2;simp only [lN_,nZ_] at hl2
      have h2:=hscanSome r1 [] y r2 (rp bEll.length) [] [] [] (1,none) hs2
      simp only [lN_,nZ_,runAfterScan] at h2
      have h2b:=hrevToTmp r2 y.reverse (rp bEll.length) [] [] [] [] (1,some (some false))
      simp only [bT_,↓reduceIte,rR_,aN_,lR_] at h2b
      have h2c:=hencY r2 (rp bEll.length) y [] (1,none)
      simp only [aN_] at h2c
      have h3:=hloop r2 (delimit y).reverse bEll.length none (by omega) (by omega)
      have h4:=hrevOut ((invRunLoop inv bEll.length r2.length r2).reverse++(delimit y).reverse) [] (0,none)
      have hrev_eq : ((invRunLoop inv bEll.length r2.length r2).reverse++(delimit y).reverse).reverse++[] =
        delimit y++invRunLoop inv bEll.length r2.length r2:=by
       simp
      rw [hrev_eq] at h4
      have hout_le:=houtLen r2 bEll.length (by omega) (by omega)
      have hrev_len : ((invRunLoop inv bEll.length r2.length r2).reverse++(delimit y).reverse).length ≤
        r2.length * (2 * s0.length+1)+(2 * y.length+1):=by
       simp only [lA_,lR_,lDl];omega
      have hmul1 : (r2.length+1) * Cq+(r2.length * (2 * s0.length+1)+(2 * y.length+1)+1) +
        ((bEll.length+1)+(bEll.length+1)+(y.length+1)+(y.length+1)+(y.length+1)) ≤
        Tpoly.eval s0.length:=by
       rw [hT]
       have hCq_le : Cq+(2 * s0.length+1) ≤
         hinv.time.eval (3 * s0.length+2)+(oBP hinv).eval (3 * s0.length+2)+20 * s0.length+30:=by
        dsimp [Cq];omega
       have hr2_le : r2.length+1 ≤ s0.length+1:=by omega
       nlinarith
      exact eCh (eAp (eAp (eAp (eAp (eAp h1 h1b) h2) h2b) h2c) h3) h4
       (by omega)
   refine ⟨⟨hall.steps,?_⟩,hall.steps_le_m⟩
   let runTM : FinTM2:={
    K:=Fin 8 ⊕ hinv.tm.K,k₀ := inl 0,k₁ := inl 7,
    Γ := sumΓ runCtrlΓ hinv.tm.Γ,Γk₀Fin:=inferInstanceAs (Fintype Bool),
    Λ := RL_ ⊕ hinv.tm.Λ,main:=inl .scan,
    σ := RunCtrlVar × hinv.tm.σ,initialState:=((0,none),qI0),m:=prog
   }
   have hinit : initList runTM (List.map (Equiv.refl Bool).invFun s0) =
     ⟨some (inl .scan),((0,none),qI0),
      cS (RS.mk s0 [] [] [] [] [] [] []).k_ nSb⟩ := by
    unfold initList runTM;congr 1;funext k
    cases k with
    | inl i=>fin_cases i <;> simp [cS,RS.k_]
    | inr j=>simp [cS,nSb]
   have hhalt : Option.map (haltList runTM) (some (List.map (Equiv.refl Bool).invFun (iRn_ inv s0))) =
     some ⟨none,((0,none),qI0),
      cS (RS.mk [] [] [] [] [] [] [] (iRn_ inv s0)).k_ nSb⟩ := by
    simp only [mS_];congr 1;unfold haltList runTM;congr 1;funext k
    cases k with
    | inl i=>fin_cases i <;> simp [cS,RS.k_]
    | inr j=>simp [cS,nSb]
   exact Eq.trans (congrArg (fun c=>(flip bind sR)^[hall.steps] (some c)) hinit)
    (Eq.trans hall.evals_in_steps hhalt.symm)
 }⟩
lemma pow_lt_two_pow_of_ge (d : ℕ) : ∃ M : ℕ,∀ m ≥ M,m ^ d < 2 ^ m:=by
 let r:=d+1
 refine ⟨r * (2 * r) ^ d+r,fun m hm => ?_⟩
 let q:=m / r
 have hr : 0 < r:=Nat.succ_pos d
 have hq1 : (2 * r) ^ d+1 ≤ q:=by
  have : r * ((2 * r) ^ d+1) ≤ m:=by linarith
  exact (Nat.le_div_iff_mul_le hr).mpr (by rw [Nat.mul_comm];exact this)
 have hq_pos : 1 ≤ q:=by omega
 have hm_lt : m ≤ 2 * r * q:=by
  have hdiv:=Nat.div_add_mod m r
  have hmod:=Nat.mod_lt m hr
  dsimp [q] at *;nlinarith
 have hmd : m ^ d ≤ q ^ r:=by
  calc m ^ d ≤ (2 * r * q) ^ d:=Nat.pow_le_pow_left hm_lt d
   _=(2 * r) ^ d * q ^ d:=mul_pow _ _ _
   _ ≤ q * q ^ d:=Nat.mul_le_mul_right _ (by omega)
   _=q ^ r:=by simp [r,pow_succ,Nat.mul_comm]
 have hq2 : q < 2 ^ q:=Nat.lt_two_pow_self
 have hqr : q ^ r < (2 ^ q) ^ r:=Nat.pow_lt_pow_left hq2 (Nat.succ_ne_zero d)
 have hmul_le : q * r ≤ m:=by rw [Nat.mul_comm];exact Nat.mul_div_le m r
 calc m ^ d ≤ q ^ r:=hmd
  _ < (2 ^ q) ^ r:=hqr
  _=2 ^ (q * r):=(pow_mul 2 q r).symm
  _ ≤ 2 ^ m:=Nat.pow_le_pow_right (by omega) hmul_le
lemma exists_poly_lt_two_pow_half (d : ℕ) :
  ∃ L₀ : ℕ,1 ≤ L₀ ∧ ∀ ℓ ≥ L₀,2 * (ℓ + 1) ^ d < 2 ^ (ℓ / 2):=by
 obtain ⟨M,hM⟩ := pow_lt_two_pow_of_ge (d+1)
 refine ⟨max (2 * M) (2 * (2 * 4 ^ d)+2),by omega,fun ℓ hℓ => ?_⟩
 let m := ℓ / 2
 have hmM : M ≤ m:=by omega
 have hmC : 2 * 4 ^ d ≤ m:=by omega
 have hm1 : 1 ≤ m:=by omega
 have hℓm : ℓ + 1 ≤ 4 * m:=by omega
 calc 2 * (ℓ + 1) ^ d ≤ 2 * (4 * m) ^ d:=Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hℓm d)
  _=(2 * 4 ^ d) * m ^ d:=by rw [mul_pow];ring
  _ ≤ m * m ^ d:=Nat.mul_le_mul_right _ hmC
  _=m ^ (d+1):=by rw [pow_succ,Nat.mul_comm]
  _ < 2 ^ m:=hM m hmM
lemma two_mul_pow_lt_two_pow_exp (c ℓ : ℕ) : 2 * ℓ ^ c < 2 ^ (c * ℓ + 2):=by
 have h1 : ℓ ^ c ≤ (2 ^ ℓ) ^ c:=Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) c
 rw [← pow_mul,Nat.mul_comm ℓ c] at h1
 have h2 : 2 ^ (c * ℓ + 2)=4 * 2 ^ (c * ℓ):=by rw [pow_add];ring
 have hpos : 0 < 2 ^ (c * ℓ):=Nat.pos_of_ne_zero (by positivity)
 omega
lemma halving_pow_le {a : ℕ} (ha : 1 ≤ a) :
  (1 - 1 / (a : ℚ)) ^ a ≤ (1 / 2 : ℚ):=by
 have ha_pos : (0 : ℚ) < (a : ℚ):=by exact_mod_cast ha
 have ha1_pos : (0 : ℚ) < (a : ℚ)+1:=by linarith
 have h0 : (0 : ℚ) ≤ 1 - 1 / (a : ℚ):=by
  rw [sub_nonneg,div_le_one ha_pos];exact_mod_cast ha
 have hle : 1 - 1 / (a : ℚ) ≤ (a : ℚ) / ((a : ℚ)+1):=by
  rw [sub_div' (ne_of_gt ha_pos),div_le_div_iff₀ ha_pos ha1_pos]
  nlinarith
 have hpow1 : (1 - 1 / (a : ℚ)) ^ a ≤ ((a : ℚ) / ((a : ℚ)+1)) ^ a :=
  pow_le_pow_left₀ h0 hle a
 have hbern : (2 : ℚ) ≤ (1+1 / (a : ℚ)) ^ a:=by
  have hge : (-2 : ℚ) ≤ 1 / (a : ℚ):=by
   have : (0 : ℚ) ≤ 1 / (a : ℚ):=by positivity
   linarith
  have h1:=one_add_mul_le_pow hge a
  have hmul : (a : ℚ) * (1 / (a : ℚ))=1:=by field_simp
  linarith
 have hinv_eq : ((a : ℚ) / ((a : ℚ)+1)) ^ a=((1+1 / (a : ℚ)) ^ a)⁻¹ := by
  rw [← inv_pow]
  congr 1
  field_simp
 rw [hinv_eq] at hpow1
 calc (1 - 1 / (a : ℚ)) ^ a ≤ ((1+1 / (a : ℚ)) ^ a)⁻¹ := hpow1
  _ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) hbern
  _=1 / 2:=by norm_num
lemma one_sub_div_pow_mul_le {a b : ℕ} (ha : 1 ≤ a) :
  (1 - 1 / (a : ℚ)) ^ (a * b) ≤ (1 / 2 : ℚ) ^ b:=by
 rw [pow_mul]
 have h0 : (0 : ℚ) ≤ (1 - 1 / (a : ℚ)) ^ a:=by
  apply pow_nonneg
  have ha_pos : (0 : ℚ) < (a : ℚ):=by exact_mod_cast ha
  rw [sub_nonneg,div_le_one ha_pos];exact_mod_cast ha
 exact pow_le_pow_left₀ h0 (halving_pow_le ha) b
lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
  (p : α → Prop) [DecidablePred p] :
  (s.filter p).card+(s.filter fun x => ¬ p x).card=s.card:=by
 rw [← Finset.card_union_of_disjoint,Finset.filter_union_filter_not_eq]
 rw [Finset.disjoint_left];intro x h1 h2
 simp only [Finset.mem_filter] at h1 h2;exact h2.2 h1.2
lemma card_filter_pi {α : Type*} [Fintype α] [DecidableEq α]
  (P : α → Prop) [DecidablePred P] (n : ℕ) :
  (Finset.univ.filter fun f : Fin n → α => ∀ i,P (f i)).card =
   (Finset.univ.filter P).card ^ n:=by
 have heq : (Finset.univ.filter fun f : Fin n → α => ∀ i,P (f i)) =
   Fintype.piFinset (fun _ : Fin n=>Finset.univ.filter P):=by
  ext f;simp [Fintype.mem_piFinset]
 rw [heq,Fintype.card_piFinset]
 simp
lemma card_filter_fst {α β : Type*} [Fintype α] [Fintype β]
  (P : α → Prop) [DecidablePred P] :
  (Finset.univ.filter fun q : α × β => P q.1).card =
   (Finset.univ.filter P).card * Fintype.card β := by
 have heq : (Finset.univ.filter fun q : α × β => P q.1) =
   (Finset.univ.filter P) ×ˢ (Finset.univ : Finset β):=by
  ext q;simp
 rw [heq,Finset.card_product,Finset.card_univ]
lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
   (e : α ≃ β) (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
   (h : ∀ a,P a ↔ Q (e a)) :
   (Finset.univ.filter P).card=(Finset.univ.filter Q).card:=by
 refine Finset.card_bij (fun a _=>e a) (fun a ha => ?_) (fun a₁ _ a₂ _ heq=>e.injective heq) (fun b hb => ?_)
 · simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢;exact (h a).mp ha
 · refine ⟨e.symm b,?_,e.apply_symm_apply b⟩
   simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hb ⊢
   rw [h,e.apply_symm_apply];exact hb
lemma card_sum_update_involution {α β : Type*} [Fintype α] [Fintype β]
   {t : ℕ} (i : Fin t) (S : Finset α)
   (P : (Fin t → α) → β → Prop)
   [DecidablePred (fun q : (Fin t → α) × β => P q.1 q.2)]
   [DecidablePred (fun q : (Fin t → α) × β => q.1 i ∈ S ∧ P q.1 q.2)]
   [∀ x,DecidablePred (fun q : (Fin t → α) × β => P (update q.1 i x) q.2)] :
   ∑ x ∈ S,(Finset.univ.filter fun q : (Fin t → α) × β => P (update q.1 i x) q.2).card =
     Fintype.card α * (Finset.univ.filter fun q : (Fin t → α) × β => q.1 i ∈ S ∧ P q.1 q.2).card:=by
 classical
 let LHS : Finset (α × ((Fin t → α) × β)) :=
   Finset.univ.filter fun p=>p.1 ∈ S ∧ P (update p.2.1 i p.1) p.2.2
 let RHS : Finset (α × ((Fin t → α) × β)) :=
   (Finset.univ : Finset α) ×ˢ (Finset.univ.filter fun q : (Fin t → α) × β => q.1 i ∈ S ∧ P q.1 q.2)
 have hLHS : LHS.card = ∑ x ∈ S,(Finset.univ.filter fun q : (Fin t → α) × β => P (update q.1 i x) q.2).card:=by
   have hbij : LHS=S.biUnion (fun x=>(Finset.univ.filter fun q : (Fin t → α) × β => P (update q.1 i x) q.2).image (fun q=>(x,q))):=by
     ext ⟨x,q⟩;simp [LHS]
   rw [hbij,Finset.card_biUnion]
   · refine Finset.sum_congr rfl fun x _=>Finset.card_image_of_injective _ (fun _ _ h=>(Prod.mk.inj h).2)
   · intro x₁ _ x₂ _ hne
     change Disjoint _ _
     rw [Finset.disjoint_left]
     intro p hp1 hp2
     simp only [Finset.mem_image] at hp1 hp2
     rcases hp1 with ⟨_,_,rfl⟩
     rcases hp2 with ⟨_,_,h2⟩
     exact hne (Prod.mk.inj h2).1.symm
 have hRHS : RHS.card=Fintype.card α * (Finset.univ.filter fun q : (Fin t → α) × β => q.1 i ∈ S ∧ P q.1 q.2).card:=by
   rw [Finset.card_product,Finset.card_univ]
 rw [← hLHS,← hRHS]
 refine Finset.card_bij (fun p _=>(p.2.1 i,(update p.2.1 i p.1,p.2.2))) ?_ ?_ ?_
 · intro ⟨x,xs,rg⟩ hp
   simp only [LHS,RHS,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product] at hp ⊢
   exact ⟨by simpa using hp.1,hp.2⟩
 · intro ⟨x₁,xs₁,rg₁⟩ _ ⟨x₂,xs₂,rg₂⟩ _ heq
   simp only [Prod.mk.injEq] at heq
   rcases heq with ⟨hxi,hupd,hrg⟩
   have hx : x₁ = x₂ := by
     have:=congrFun hupd i;simp at this;exact this
   have hxs : xs₁ = xs₂ := by
     funext j
     by_cases hj : j=i
     · subst hj;exact hxi
     · have:=congrFun hupd j;simp [hj] at this;exact this
   subst hx;subst hxs;subst hrg;rfl
 · intro ⟨a,xs,rg⟩ hq
   simp only [RHS,Finset.mem_product,Finset.mem_univ,true_and,Finset.mem_filter] at hq
   refine ⟨(xs i,(update xs i a,rg)),?_,?_⟩
   · simp only [LHS,Finset.mem_filter,Finset.mem_univ,true_and,Function.update_idem,Function.update_eq_self]
     exact hq
   · simp
def splitDomEquiv (n t ℓ : ℕ) (h : t * ℓ ≤ n) (hℓ : 1 ≤ ℓ) :
   (Fin n → Bool) ≃ (Fin t → Fin ℓ → Bool) × (Fin (n - t * ℓ) → Bool) where
 toFun z :=
   (fun i j=>z ⟨i.val * ℓ + j.val,by
     have hi : i.val+1 ≤ t:=i.isLt
     have h1 : i.val * ℓ + ℓ ≤ t * ℓ := by nlinarith
     omega⟩,
    fun k=>z ⟨t * ℓ + k.val,by omega⟩)
 invFun p idx :=
   if hlt : idx.val < t * ℓ then
     p.1 ⟨idx.val / ℓ,Nat.div_lt_of_lt_mul (by linarith)⟩ ⟨idx.val % ℓ,Nat.mod_lt _ (by omega)⟩
   else
     p.2 ⟨idx.val - t * ℓ,by omega⟩
 left_inv z:=by
   funext idx
   by_cases hlt : idx.val < t * ℓ
   · simp only [hlt,↓reduceDIte]
     congr 1;ext;dsimp;rw [Nat.mul_comm,Nat.div_add_mod]
   · simp only [hlt,↓reduceDIte]
     congr 1;ext;dsimp;omega
 right_inv p:=by
   rcases p with ⟨xs,suf⟩
   ext i j
   · have hlt : i.val * ℓ + j.val < t * ℓ := by
       have hi : i.val+1 ≤ t:=i.isLt
       have h1 : i.val * ℓ + ℓ ≤ t * ℓ := by nlinarith
       omega
     simp only [hlt,↓reduceDIte]
     have hd : (i.val * ℓ + j.val) / ℓ = i.val:=by
       rw [Nat.mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt j.isLt,Nat.add_zero]
     have hm : (i.val * ℓ + j.val) % ℓ = j.val:=by
       rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
     congr 1 <;> ext <;> assumption
   · have hnot : ¬ (t * ℓ + i.val < t * ℓ):=by omega
     simp only [hnot,↓reduceDIte]
     congr 1;ext;dsimp;omega
lemma splitBlocks_ofFn_eq (n t ℓ : ℕ) (h : t * ℓ ≤ n) (hℓ : 1 ≤ ℓ) (z : Fin n → Bool) :
   spB t ℓ (ofFn z) =
     ofFn (fun i : Fin t=>ofFn ((splitDomEquiv n t ℓ h hℓ z).1 i)):=by
 refine List.ext_getElem (by simp [splitBlocks_length]) fun i hi1 hi2 => ?_
 simp only [List.length_ofFn] at hi2
 rw [splitBlocks_getElem t ℓ (ofFn z) i hi2,List.getElem_ofFn]
 refine List.ext_getElem ?_ fun j hj1 hj2 => ?_
 · simp only [List.length_take,List.length_drop,List.length_ofFn]
   have : (i+1) * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ hi2
   have : i * ℓ + ℓ ≤ n:=by nlinarith
   omega
 · simp only [List.length_ofFn] at hj2
   simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn,splitDomEquiv,Equiv.coe_fn_mk]
def splitPrefixEquiv (m n : ℕ) (h : m ≤ n) :
   (Fin n → Bool) ≃ (Fin m → Bool) × (Fin (n - m) → Bool) where
 toFun r:=(fun i=>r ⟨i.val,by omega⟩,fun j=>r ⟨m+j.val,by omega⟩)
 invFun p idx :=
   if hlt : idx.val < m then p.1 ⟨idx.val,hlt⟩ else p.2 ⟨idx.val - m,by omega⟩
 left_inv r:=by
   funext idx
   by_cases hlt : idx.val < m
   · simp [hlt]
   · simp only [hlt,↓reduceDIte];congr 1;ext;dsimp;omega
 right_inv p:=by
   rcases p with ⟨a,b⟩
   ext i
   · simp [i.isLt]
   · have : ¬ (m+i.val < m):=by omega
     simp only [this,↓reduceDIte];congr 1;ext;dsimp;omega
lemma ofFn_take_eq (m n : ℕ) (h : m ≤ n) (r : Fin n → Bool) :
  (ofFn r).take m=ofFn (splitPrefixEquiv m n h r).1:=by
 refine List.ext_getElem (by simp;omega) fun j hj1 hj2 => ?_
 simp [splitPrefixEquiv]
lemma takePad_of_le (m : ℕ) :
  ∀ r : List Bool,m ≤ r.length → tPd_ m r=(r.take m,r.drop m)
 | r,hm=>by
  induction m generalizing r with
  | zero=>simp [tPd_]
  | succ m ih =>
   cases r with
   | nil=>simp at hm
   | cons b rs =>
    simp only [lC_] at hm
    simp only [tPd_,ih rs (by omega),List.take_succ_cons,List.drop_succ_cons]
lemma splitBlocksPad_of_le (t ℓ : ℕ) :
  ∀ r : List Bool,t * ℓ ≤ r.length → sBP_ t ℓ r=(spB t ℓ r,r.drop (t * ℓ)):=by
 induction t with
 | zero=>intro r _;simp [sBP_,spB]
 | succ t ih =>
  intro r hr
  have hℓle : ℓ ≤ r.length:=by
   have : 1 * ℓ ≤ (t+1) * ℓ := Nat.mul_le_mul_right ℓ (Nat.succ_pos t)
   omega
  have hrem : t * ℓ ≤ (r.drop ℓ).length:=by
   rw [List.length_drop,Nat.succ_mul] at *;omega
  simp only [sBP_,takePad_of_le ℓ r hℓle,ih (r.drop ℓ) hrem,spB,List.drop_drop]
  congr 2;rw [Nat.succ_mul,Nat.add_comm]
lemma splitTrials_of_le (S t ℓ cu : ℕ) :
  ∀ r : List Bool,S * (t * ℓ + cu) ≤ r.length →
   sTr_ S t ℓ cu r =
    ofFn (fun j : Fin S =>
     let s:=r.drop (j.val * (t * ℓ + cu))
     (spB t ℓ s,(s.drop (t * ℓ)).take cu)):=by
 induction S with
 | zero=>intro r _;simp [sTr_]
 | succ S ih =>
  intro r hr
  have h1 : t * ℓ ≤ r.length:=by
   have : 1 * (t * ℓ + cu) ≤ (S+1) * (t * ℓ + cu):=Nat.mul_le_mul_right _ (Nat.succ_pos S)
   omega
  have h2 : cu ≤ (r.drop (t * ℓ)).length:=by
   rw [List.length_drop]
   have : 1 * (t * ℓ + cu) ≤ (S+1) * (t * ℓ + cu):=Nat.mul_le_mul_right _ (Nat.succ_pos S)
   omega
  have h3 : S * (t * ℓ + cu) ≤ ((r.drop (t * ℓ)).drop cu).length:=by
   rw [List.length_drop,List.length_drop,Nat.succ_mul] at *;omega
  simp only [sTr_,splitBlocksPad_of_le t ℓ r h1,takePad_of_le cu (r.drop (t * ℓ)) h2,
   ih ((r.drop (t * ℓ)).drop cu) h3,List.ofFn_succ,Fin.val_zero,Nat.zero_mul,List.drop_zero]
  congr 1
  congr 1;funext j
  simp only [Fin.val_succ,List.drop_drop]
  have heq : t * ℓ + cu+j.val * (t * ℓ + cu)=(j.val+1) * (t * ℓ + cu):=by ring
  rw [heq]
def splitTrialsEquiv (S t ℓ cu : ℕ) (ht : 1 ≤ t) (hℓ : 1 ≤ ℓ) :
   (Fin (S * (t * ℓ + cu)) → Bool) ≃ (Fin S → (Fin t → Fin ℓ → Bool) × (Fin cu → Bool)) where
 toFun R j :=
   (fun i b=>R ⟨j.val * (t * ℓ + cu)+(i.val * ℓ + b.val),by
     have h1 : i.val * ℓ + b.val < t * ℓ := by
       have : (i.val+1) * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ i.isLt
       nlinarith [b.isLt]
     have h2 : (j.val+1) * (t * ℓ + cu) ≤ S * (t * ℓ + cu):=Nat.mul_le_mul_right _ j.isLt
     nlinarith⟩,
    fun k=>R ⟨j.val * (t * ℓ + cu)+t * ℓ + k.val,by
     have h2 : (j.val+1) * (t * ℓ + cu) ≤ S * (t * ℓ + cu):=Nat.mul_le_mul_right _ j.isLt
     nlinarith [k.isLt]⟩)
 invFun tr idx :=
   let B:=t * ℓ + cu
   have hB : 0 < B:=by have : 1 ≤ t * ℓ := Nat.mul_pos ht hℓ;omega
   let j : Fin S:=⟨idx.val / B,Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm B S];exact idx.isLt)⟩
   let rem:=idx.val % B
   have hrem : rem < B:=Nat.mod_lt _ hB
   if hlt : rem < t * ℓ then
     (tr j).1 ⟨rem / ℓ,Nat.div_lt_of_lt_mul (by linarith)⟩ ⟨rem % ℓ,Nat.mod_lt _ (by omega)⟩
   else
     (tr j).2 ⟨rem - t * ℓ,by omega⟩
 left_inv R:=by
   funext idx
   dsimp only
   have hB : 0 < t * ℓ + cu:=by have : 1 ≤ t * ℓ := Nat.mul_pos ht hℓ;omega
   by_cases hlt : idx.val % (t * ℓ + cu) < t * ℓ
   · simp only [hlt,↓reduceDIte]
     congr 1;ext;dsimp
     have h1 : idx.val % (t * ℓ + cu) / ℓ * ℓ + idx.val % (t * ℓ + cu) % ℓ = idx.val % (t * ℓ + cu):=by
       rw [Nat.mul_comm,Nat.div_add_mod]
     have h2 : idx.val / (t * ℓ + cu) * (t * ℓ + cu)+idx.val % (t * ℓ + cu)=idx.val:=by
       rw [Nat.mul_comm,Nat.div_add_mod]
     omega
   · simp only [hlt,↓reduceDIte]
     congr 1;ext;dsimp
     have h2 : idx.val / (t * ℓ + cu) * (t * ℓ + cu)+idx.val % (t * ℓ + cu)=idx.val:=by
       rw [Nat.mul_comm,Nat.div_add_mod]
     omega
 right_inv tr:=by
   funext j
   have hB : 0 < t * ℓ + cu:=by have : 1 ≤ t * ℓ := Nat.mul_pos ht hℓ;omega
   ext i b
   · dsimp only
     have hrem_lt : i.val * ℓ + b.val < t * ℓ := by
       have : (i.val+1) * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ i.isLt
       nlinarith [b.isLt]
     have hrem_B : i.val * ℓ + b.val < t * ℓ + cu:=by omega
     have hdivB : (j.val * (t * ℓ + cu)+(i.val * ℓ + b.val)) / (t * ℓ + cu)=j.val:=by
       rw [Nat.mul_comm,Nat.mul_add_div hB,Nat.div_eq_of_lt hrem_B,Nat.add_zero]
     have hmodB : (j.val * (t * ℓ + cu)+(i.val * ℓ + b.val)) % (t * ℓ + cu)=i.val * ℓ + b.val:=by
       rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hrem_B]
     have hdivℓ : (i.val * ℓ + b.val) / ℓ = i.val:=by
       rw [Nat.mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt b.isLt,Nat.add_zero]
     have hmodℓ : (i.val * ℓ + b.val) % ℓ = b.val:=by
       rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt b.isLt]
     simp only [hmodB,hrem_lt,↓reduceDIte]
     have hj : (⟨(j.val * (t * ℓ + cu)+(i.val * ℓ + b.val)) / (t * ℓ + cu),
         Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (t * ℓ + cu) S];have : (j.val+1) * (t * ℓ + cu) ≤ S * (t * ℓ + cu):=Nat.mul_le_mul_right _ j.isLt;nlinarith)⟩ : Fin S)=j:=by
       ext;exact hdivB
     have hi' : (⟨(i.val * ℓ + b.val) / ℓ,Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin t)=i:=by
       ext;exact hdivℓ
     have hb' : (⟨(i.val * ℓ + b.val) % ℓ,Nat.mod_lt _ (by omega)⟩ : Fin ℓ)=b:=by
       ext;exact hmodℓ
     rw [hj,hi',hb']
   · dsimp only
     have hrem_B : t * ℓ + i.val < t * ℓ + cu:=by omega
     have hadd : j.val * (t * ℓ + cu)+t * ℓ + i.val=j.val * (t * ℓ + cu)+(t * ℓ + i.val):=by omega
     have hdivB : (j.val * (t * ℓ + cu)+t * ℓ + i.val) / (t * ℓ + cu)=j.val:=by
       rw [hadd,Nat.mul_comm,Nat.mul_add_div hB,Nat.div_eq_of_lt hrem_B,Nat.add_zero]
     have hmodB : (j.val * (t * ℓ + cu)+t * ℓ + i.val) % (t * ℓ + cu)=t * ℓ + i.val:=by
       rw [hadd,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hrem_B]
     have hnot : ¬ (t * ℓ + i.val < t * ℓ):=by omega
     simp only [hmodB,hnot,↓reduceDIte]
     have hj : (⟨(j.val * (t * ℓ + cu)+t * ℓ + i.val) / (t * ℓ + cu),
         Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (t * ℓ + cu) S];have : (j.val+1) * (t * ℓ + cu) ≤ S * (t * ℓ + cu):=Nat.mul_le_mul_right _ j.isLt;nlinarith)⟩ : Fin S)=j:=by
       ext;exact hdivB
     have hk : (⟨t * ℓ + i.val - t * ℓ,by omega⟩ : Fin cu)=i:=by ext;simp
     rw [hj,hk]
lemma splitTrials_ofFn_eq (S t ℓ cu : ℕ) (ht : 1 ≤ t) (hℓ : 1 ≤ ℓ)
   (R : Fin (S * (t * ℓ + cu)) → Bool) :
   sTr_ S t ℓ cu (ofFn R) =
     ofFn (fun j : Fin S =>
       (ofFn (fun i : Fin t=>ofFn ((splitTrialsEquiv S t ℓ cu ht hℓ R j).1 i)),
        ofFn ((splitTrialsEquiv S t ℓ cu ht hℓ R j).2))):=by
 rw [splitTrials_of_le S t ℓ cu (ofFn R) (by simp)]
 congr 1;funext j
 dsimp only
 congr 1
 · refine List.ext_getElem (by simp [splitBlocks_length]) fun i hi1 hi2 => ?_
   simp only [List.length_ofFn] at hi2
   rw [splitBlocks_getElem _ _ _ i hi2,List.getElem_ofFn,List.drop_drop]
   refine List.ext_getElem ?_ fun b hb1 hb2 => ?_
   · simp only [List.length_take,List.length_drop,List.length_ofFn]
     have h1 : (i+1) * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ hi2
     have h2 : (j.val+1) * (t * ℓ + cu) ≤ S * (t * ℓ + cu):=Nat.mul_le_mul_right _ j.isLt
     have h3 : j.val * (t * ℓ + cu)+i * ℓ + ℓ ≤ S * (t * ℓ + cu):=by nlinarith
     omega
   · simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn,splitTrialsEquiv,Equiv.coe_fn_mk]
     congr 1;ext;dsimp;omega
 · refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
   · simp only [List.length_take,List.length_drop,List.length_ofFn]
     have h2 : (j.val+1) * (t * ℓ + cu) ≤ S * (t * ℓ + cu):=Nat.mul_le_mul_right _ j.isLt
     have h3 : j.val * (t * ℓ + cu)+t * ℓ + cu ≤ S * (t * ℓ + cu):=by nlinarith
     omega
   · simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn,splitTrialsEquiv,Equiv.coe_fn_mk]
     congr 1;ext;dsimp;omega
open scoped Classical in
lemma yao_stepA_bad_bound
   (c k n ℓ t cn : ℕ) (hℓ_pos : 1 ≤ ℓ) (ht_eq : t = ℓ ^ (c+1)) (hn_pos : 1 ≤ n)
   (hn_lt_U : n < (ℓ + 1) ^ (c+2))
   (hpoly : 2 * (ℓ + 1) ^ ((c+2) * k) < 2 ^ (ℓ / 2))
   (invOK : (Fin t → Fin ℓ → Bool) → (Fin cn → Bool) → Prop)
   (hsucc_invOK :
     1 / (n : ℚ) ^ k ≤
       ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool)=>invOK q.1 q.2).card : ℚ) /
         (2 : ℚ) ^ (t * ℓ + cn)) :
   let P : Fin t → (Fin ℓ → Bool) → ℚ := fun i x =>
     ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) =>
       invOK (update q.1 i x) q.2).card : ℚ) / (2 : ℚ) ^ (t * ℓ + cn)
   let a : (Fin ℓ → Bool) → ℚ := fun x=>(∑ i : Fin t,P i x) / (t : ℚ)
   let BAD : Finset (Fin ℓ → Bool):=Finset.univ.filter fun x=>a x < 1 / (2 * (t : ℚ) * (n : ℚ) ^ k)
   (BAD.card : ℚ) / (2 : ℚ) ^ ℓ ≤ 1 / (2 * (ℓ : ℚ) ^ c):=by
 intro P a BAD
 let thresh : ℚ := 1 / (2 * (t : ℚ) * (n : ℚ) ^ k)
 let GOOD : Finset (Fin ℓ → Bool):=Finset.univ.filter fun x => ¬ (a x < thresh)
 have ht_pos : 1 ≤ t:=by rw [ht_eq];exact Nat.one_le_pow _ _ hℓ_pos
 have ht_q : (0 : ℚ) < (t : ℚ):=by exact_mod_cast ht_pos
 have h2ℓ_pos : (0 : ℚ) < (2 : ℚ) ^ ℓ := by positivity
 have hGB_card : GOOD.card+BAD.card=2 ^ ℓ := by
   have h1:=card_filter_add_not (Finset.univ : Finset (Fin ℓ → Bool)) (fun x=>a x < thresh)
   simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h1
   change BAD.card+GOOD.card=2 ^ ℓ at h1;omega
 by_contra hgt;push Not at hgt
 have hGOOD_frac : (GOOD.card : ℚ) / (2 : ℚ) ^ ℓ ≤ 1 - 1 / (2 * (ℓ : ℚ) ^ c):=by
   have hsum : (GOOD.card : ℚ)+(BAD.card : ℚ)=(2 : ℚ) ^ ℓ := by exact_mod_cast hGB_card
   have : (GOOD.card : ℚ) / (2 : ℚ) ^ ℓ = 1 - (BAD.card : ℚ) / (2 : ℚ) ^ ℓ := by
     field_simp;linarith
   linarith
 have hallGood_card :
     (Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) => ∀ i,q.1 i ∈ GOOD).card =
       GOOD.card ^ t * 2 ^ cn:=by
   rw [card_filter_fst (fun xs : Fin t → Fin ℓ → Bool => ∀ i,xs i ∈ GOOD),
     card_filter_pi (fun x : Fin ℓ → Bool=>x ∈ GOOD) t]
   have hgf : (Finset.univ.filter fun x : Fin ℓ → Bool=>x ∈ GOOD)=GOOD:=by ext x;simp
   rw [hgf];simp [Fintype.card_pi]
 have hallGood_prob :
     ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) => ∀ i,q.1 i ∈ GOOD).card : ℚ) /
       (2 : ℚ) ^ (t * ℓ + cn) < 1 / (2 * (n : ℚ) ^ k):=by
   have hcast : ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) => ∀ i,q.1 i ∈ GOOD).card : ℚ) /
       (2 : ℚ) ^ (t * ℓ + cn)=((GOOD.card : ℚ) / (2 : ℚ) ^ ℓ) ^ t:=by
     rw [hallGood_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_add,
       mul_div_mul_right _ _ (by positivity),div_pow,← pow_mul,Nat.mul_comm ℓ t]
   rw [hcast]
   have h1 : ((GOOD.card : ℚ) / (2 : ℚ) ^ ℓ) ^ t ≤ (1 - 1 / (2 * (ℓ : ℚ) ^ c)) ^ t :=
     pow_le_pow_left₀ (by positivity) hGOOD_frac t
   have ha1 : 1 ≤ 2 * ℓ ^ c:=by have : 1 ≤ ℓ ^ c:=Nat.one_le_pow _ _ hℓ_pos;omega
   have hbase_le1 : 1 - 1 / ((2 * ℓ ^ c : ℕ) : ℚ) ≤ 1:=by
     have : (0 : ℚ) ≤ 1 / ((2 * ℓ ^ c : ℕ) : ℚ):=by positivity
     linarith
   have hbase_ge0 : (0 : ℚ) ≤ 1 - 1 / ((2 * ℓ ^ c : ℕ) : ℚ):=by
     have hpos : (0 : ℚ) < ((2 * ℓ ^ c : ℕ) : ℚ):=by exact_mod_cast ha1
     rw [sub_nonneg,div_le_one hpos];exact_mod_cast ha1
   have hexp_le : (2 * ℓ ^ c) * (ℓ / 2) ≤ t:=by
     rw [ht_eq,pow_succ]
     have : 2 * (ℓ / 2) ≤ ℓ := by omega
     calc (2 * ℓ ^ c) * (ℓ / 2) = ℓ ^ c * (2 * (ℓ / 2)):=by ring
       _ ≤ ℓ ^ c * ℓ := Nat.mul_le_mul_left _ this
   have hcast_base : (1 - 1 / (2 * (ℓ : ℚ) ^ c))=1 - 1 / ((2 * ℓ ^ c : ℕ) : ℚ):=by push_cast;rfl
   have h2 : (1 - 1 / (2 * (ℓ : ℚ) ^ c)) ^ t ≤ (1 / 2 : ℚ) ^ (ℓ / 2):=by
     rw [hcast_base]
     calc (1 - 1 / ((2 * ℓ ^ c : ℕ) : ℚ)) ^ t
         ≤ (1 - 1 / ((2 * ℓ ^ c : ℕ) : ℚ)) ^ ((2 * ℓ ^ c) * (ℓ / 2)) :=
           pow_le_pow_of_le_one hbase_ge0 hbase_le1 hexp_le
       _ ≤ (1 / 2 : ℚ) ^ (ℓ / 2):=one_sub_div_pow_mul_le ha1
   have h3 : (1 / 2 : ℚ) ^ (ℓ / 2) < 1 / (2 * (n : ℚ) ^ k):=by
     have hUk : n ^ k ≤ (ℓ + 1) ^ ((c+2) * k):=by
       rw [pow_mul];exact Nat.pow_le_pow_left (Nat.le_of_lt hn_lt_U) k
     have hlt_nat : 2 * n ^ k < 2 ^ (ℓ / 2):=lt_of_le_of_lt (Nat.mul_le_mul_left 2 hUk) hpoly
     have hlt_q : (2 : ℚ) * (n : ℚ) ^ k < (2 : ℚ) ^ (ℓ / 2):=by exact_mod_cast hlt_nat
     have hn_q : (0 : ℚ) < (n : ℚ):=by exact_mod_cast hn_pos
     rw [one_div_pow,one_div_lt_one_div (by positivity) (by positivity)]
     exact hlt_q
   linarith
 have hunion :
     (Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool)=>invOK q.1 q.2).card ≤
       (Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) => ∀ i,q.1 i ∈ GOOD).card +
       ∑ i : Fin t,(Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool)=>q.1 i ∈ BAD ∧ invOK q.1 q.2).card:=by
   have hsub : (Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool)=>invOK q.1 q.2) ⊆
       (Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) => ∀ i,q.1 i ∈ GOOD) ∪
       Finset.univ.biUnion (fun i : Fin t=>Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool)=>q.1 i ∈ BAD ∧ invOK q.1 q.2):=by
     intro q hq
     simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_biUnion] at hq ⊢
     by_cases hall : ∀ i,q.1 i ∈ GOOD
     · left;exact hall
     · right;push Not at hall
       obtain ⟨i,hi⟩ := hall
       refine ⟨i,?_,hq⟩
       simp only [GOOD,BAD,Finset.mem_filter,Finset.mem_univ,true_and,not_not] at hi ⊢
       exact hi
   exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
 have hbad_sum :
     (∑ i : Fin t,((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool)=>q.1 i ∈ BAD ∧ invOK q.1 q.2).card : ℚ)) /
       (2 : ℚ) ^ (t * ℓ + cn) ≤ 1 / (2 * (n : ℚ) ^ k):=by
   have hinv_eq : ∀ i : Fin t,
       ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool)=>q.1 i ∈ BAD ∧ invOK q.1 q.2).card : ℚ) /
         (2 : ℚ) ^ (t * ℓ + cn)=(∑ x ∈ BAD,P i x) / (2 : ℚ) ^ ℓ := by
     intro i
     have hi:=card_sum_update_involution (α := Fin ℓ → Bool) (β := Fin cn → Bool) i BAD invOK
     simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hi
     have hi_q : ∑ x ∈ BAD,((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) =>
         invOK (update q.1 i x) q.2).card : ℚ) =
       (2 : ℚ) ^ ℓ * ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) =>
         q.1 i ∈ BAD ∧ invOK q.1 q.2).card : ℚ):=by exact_mod_cast hi
     simp only [P,← Finset.sum_div]
     rw [hi_q,mul_div_assoc,mul_div_cancel_left₀ _ (ne_of_gt h2ℓ_pos)]
   rw [Finset.sum_div]
   simp_rw [hinv_eq]
   rw [← Finset.sum_div,Finset.sum_comm]
   have hinner : ∑ x ∈ BAD,∑ i : Fin t,P i x ≤ (BAD.card : ℚ) * (1 / (2 * (n : ℚ) ^ k)):=by
     have hle_each : ∀ x ∈ BAD,∑ i : Fin t,P i x ≤ 1 / (2 * (n : ℚ) ^ k):=by
       intro x hx
       simp only [BAD,Finset.mem_filter,Finset.mem_univ,true_and] at hx
       have hax : ∑ i : Fin t,P i x=(t : ℚ) * a x:=by dsimp [a];field_simp
       rw [hax]
       have h1 : (t : ℚ) * a x ≤ (t : ℚ) * thresh :=
         mul_le_mul_of_nonneg_left (le_of_lt hx) (le_of_lt ht_q)
       have h2 : (t : ℚ) * thresh=1 / (2 * (n : ℚ) ^ k):=by dsimp [thresh];field_simp
       linarith
     calc ∑ x ∈ BAD,∑ i : Fin t,P i x ≤ ∑ _x ∈ BAD,(1 / (2 * (n : ℚ) ^ k)):=Finset.sum_le_sum hle_each
       _=(BAD.card : ℚ) * (1 / (2 * (n : ℚ) ^ k)):=by simp
   have hbad_le_2ℓ : (BAD.card : ℚ) / (2 : ℚ) ^ ℓ ≤ 1:=by
     rw [div_le_one h2ℓ_pos]
     have : BAD.card ≤ 2 ^ ℓ := by omega
     exact_mod_cast this
   calc (∑ x ∈ BAD,∑ i : Fin t,P i x) / (2 : ℚ) ^ ℓ
       ≤ ((BAD.card : ℚ) * (1 / (2 * (n : ℚ) ^ k))) / (2 : ℚ) ^ ℓ :=
         div_le_div_of_nonneg_right hinner (le_of_lt h2ℓ_pos)
     _=((BAD.card : ℚ) / (2 : ℚ) ^ ℓ) * (1 / (2 * (n : ℚ) ^ k)):=by ring
     _ ≤ 1 * (1 / (2 * (n : ℚ) ^ k)):=mul_le_mul_of_nonneg_right hbad_le_2ℓ (by positivity)
     _=1 / (2 * (n : ℚ) ^ k):=one_mul _
 have hunion_q :
     ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool)=>invOK q.1 q.2).card : ℚ) /
       (2 : ℚ) ^ (t * ℓ + cn) ≤
     ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) => ∀ i,q.1 i ∈ GOOD).card : ℚ) /
       (2 : ℚ) ^ (t * ℓ + cn) +
     (∑ i : Fin t,((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool)=>q.1 i ∈ BAD ∧ invOK q.1 q.2).card : ℚ)) /
       (2 : ℚ) ^ (t * ℓ + cn):=by
   rw [← add_div]
   refine div_le_div_of_nonneg_right ?_ (by positivity)
   exact_mod_cast hunion
 have hhalf : 1 / (2 * (n : ℚ) ^ k)+1 / (2 * (n : ℚ) ^ k)=1 / (n : ℚ) ^ k:=by ring
 linarith
lemma yao_stepB_pow_bound
  (c k n ℓ t U S : ℕ) (hℓ_pos : 1 ≤ ℓ) (ht_pos : 1 ≤ t) (hn_pos : 1 ≤ n)
  (hn_lt_U : n < U) (hS_eq : S=2 * t * U ^ k * (c * ℓ + 2))
  (p fail : ℚ) (h0 : 0 ≤ 1 - p) (hp : 1 / (2 * (t : ℚ) * (n : ℚ) ^ k) ≤ p)
  (hfail : fail ≤ (1 - p) ^ S) :
  fail < 1 / (2 * (ℓ : ℚ) ^ c):=by
 have hU_ge : (n : ℚ) ^ k ≤ (U : ℚ) ^ k:=by exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_lt hn_lt_U) k
 have hth_ge : 1 / ((2 * t * U ^ k : ℕ) : ℚ) ≤ 1 / (2 * (t : ℚ) * (n : ℚ) ^ k):=by
  have hcast : ((2 * t * U ^ k : ℕ) : ℚ)=2 * (t : ℚ) * (U : ℚ) ^ k:=by push_cast;ring
  rw [hcast]
  have ht_q : (0 : ℚ) < (t : ℚ):=by exact_mod_cast ht_pos
  have hn_q : (0 : ℚ) < (n : ℚ):=by exact_mod_cast hn_pos
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact mul_le_mul_of_nonneg_left hU_ge (by positivity)
 have h1_sub_le : 1 - p ≤ 1 - 1 / ((2 * t * U ^ k : ℕ) : ℚ):=by linarith
 have ha2 : 1 ≤ 2 * t * U ^ k:=by
  have hU1 : 1 ≤ U:=by omega
  have hUk : 1 ≤ U ^ k:=Nat.one_le_pow _ _ hU1
  nlinarith
 have hlt_q : (2 : ℚ) * (ℓ : ℚ) ^ c < (2 : ℚ) ^ (c * ℓ + 2):=by
  exact_mod_cast two_mul_pow_lt_two_pow_exp c ℓ
 have hℓ_q : (0 : ℚ) < (ℓ : ℚ):=by exact_mod_cast hℓ_pos
 calc fail ≤ (1 - p) ^ S:=hfail
  _ ≤ (1 - 1 / ((2 * t * U ^ k : ℕ) : ℚ)) ^ S:=pow_le_pow_left₀ h0 h1_sub_le S
  _ ≤ (1 / 2 : ℚ) ^ (c * ℓ + 2):=by rw [hS_eq];exact one_sub_div_pow_mul_le ha2
  _ < 1 / (2 * (ℓ : ℚ) ^ c):=by
   rw [one_div_pow,one_div_lt_one_div (by positivity) (by positivity)]
   exact hlt_q
open scoped Classical in
lemma yao_stepB_good_fail
   (f : List Bool → List Bool) (c k n ℓ t U cn cu S m : ℕ)
   (inv : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ)
   (yaoInv : ℕ × List Bool × List Bool → List Bool)
   (invOK : (Fin t → Fin ℓ → Bool) → (Fin cn → Bool) → Prop)
   (hinvOK_def : ∀ xs rg,invOK xs rg ↔
     let gOf:=encB (ofFn fun i : Fin t=>f (ofFn (xs i)))
     yaoG c f (inv (n,gOf,ofFn rg))=gOf)
   (hℓ_pos : 1 ≤ ℓ) (ht_eq : t = ℓ ^ (c+1)) (ht_pos : 1 ≤ t)
   (htℓ_eq : t * ℓ = ℓ ^ (c+2)) (htℓ_le : t * ℓ ≤ n)
   (hU_eq : U=(ℓ + 1) ^ (c+2)) (hn_pos : 1 ≤ n) (hn_lt_U : n < U)
   (hcn_eq : cn=coins.eval n) (hcu_eq : cu=coins.eval U) (hcn_le_cu : cn ≤ cu)
   (hS_eq : S=2 * t * U ^ k * (c * ℓ + 2))
   (hS_eval : (polyS c k).eval ℓ = S)
   (hm_eq : m=S * (t * ℓ + cu))
   (hYaoSpec : ∀ (ℓ : ℕ) (y r : List Bool),1 ≤ ℓ →
     (∃ tr ∈ sTr_ ((polyS c k).eval ℓ) ((polyT c).eval ℓ) ℓ ((polyCoinsU c coins).eval ℓ) r,
       ∃ n,(polyL c).eval ℓ ≤ n ∧ n < (polyU c).eval ℓ ∧
       ∃ i < (polyT c).eval ℓ,
         f (((inv (n,encB ((tr.1.map f).set i y),tr.2.take (coins.eval n))).drop (i * ℓ)).take ℓ)=y) →
     f (yaoInv (ℓ,y,r))=y)
   (hYaoGImp : ∀ (z' z : List Bool),yaoG c f z' = yaoG c f z →
     ∀ i < blkCount c z.length,
       f ((z'.drop (i * ell c z.length)).take (ell c z.length)) =
       f ((z.drop (i * ell c z.length)).take (ell c z.length)))
   (hℓ_eq : ℓ = ell c n) (ht_blk : t=blkCount c n)
   (x : Fin ℓ → Bool)
   (hgood :
     let P : Fin t → (Fin ℓ → Bool) → ℚ := fun i x =>
       ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) =>
         invOK (update q.1 i x) q.2).card : ℚ) / (2 : ℚ) ^ (t * ℓ + cn)
     1 / (2 * (t : ℚ) * (n : ℚ) ^ k) ≤ (∑ i : Fin t,P i x) / (t : ℚ)) :
   ((Finset.univ.filter fun R : Fin m → Bool =>
     f (yaoInv (ℓ,f (ofFn x),ofFn R)) ≠ f (ofFn x)).card : ℚ) /
     (2 : ℚ) ^ m < 1 / (2 * (ℓ : ℚ) ^ c):=by
 let gOf : (Fin t → Fin ℓ → Bool) → List Bool :=
   fun xs=>encB (ofFn fun i : Fin t=>f (ofFn (xs i)))
 let P : Fin t → (Fin ℓ → Bool) → ℚ := fun i x =>
   ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) =>
     invOK (update q.1 i x) q.2).card : ℚ) / (2 : ℚ) ^ (t * ℓ + cn)
 let thresh : ℚ := 1 / (2 * (t : ℚ) * (n : ℚ) ^ k)
 have ht_q : (0 : ℚ) < (t : ℚ):=by exact_mod_cast ht_pos
 have hex_i : ∃ i : Fin t,thresh ≤ P i x:=by
   by_contra hall;push Not at hall
   have hne : (Finset.univ : Finset (Fin t)).Nonempty:=⟨⟨0,ht_pos⟩,Finset.mem_univ _⟩
   have hsum_lt : ∑ i : Fin t,P i x < ∑ _i : Fin t,thresh :=
     Finset.sum_lt_sum_of_nonempty hne (fun i _=>hall i)
   simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum_lt
   have hax : ∑ i : Fin t,P i x=(t : ℚ) * ((∑ i : Fin t,P i x) / (t : ℚ)):=by field_simp
   have hmul : (t : ℚ) * thresh ≤ (t : ℚ) * ((∑ i : Fin t,P i x) / (t : ℚ)) :=
     mul_le_mul_of_nonneg_left hgood (le_of_lt ht_q)
   linarith
 obtain ⟨iStar,hiStar⟩ := hex_i
 let castEq : (Fin m → Bool) ≃ (Fin (S * (t * ℓ + cu)) → Bool) :=
   Equiv.arrowCongr (finCongr hm_eq) (Equiv.refl Bool)
 let trialEq : (Fin m → Bool) ≃
     (Fin S → (Fin t → Fin ℓ → Bool) × (Fin cu → Bool)) :=
   castEq.trans (splitTrialsEquiv S t ℓ cu ht_pos hℓ_pos)
 let badTrial : ((Fin t → Fin ℓ → Bool) × (Fin cu → Bool)) → Prop:=fun tr =>
   ¬ invOK (update tr.1 iStar x) (splitPrefixEquiv cn cu hcn_le_cu tr.2).1
 have hg_ofFn : ∀ z : Fin n → Bool,
     yaoG c f (ofFn z)=gOf (splitDomEquiv n t ℓ htℓ_le hℓ_pos z).1:=by
   intro z
   simp only [yaoG,List.length_ofFn,← hℓ_eq,← ht_blk]
   rw [splitBlocks_ofFn_eq n t ℓ htℓ_le hℓ_pos z,List.map_ofFn]
   rfl
 have hfail_imp : ∀ R : Fin m → Bool,
     f (yaoInv (ℓ,f (ofFn x),ofFn R)) ≠ f (ofFn x) →
     ∀ j : Fin S,badTrial (trialEq R j):=by
   intro R hfail j hok
   apply hfail
   apply hYaoSpec ℓ (f (ofFn x)) (ofFn R) hℓ_pos
   have hofFn_cast : ofFn R=ofFn (castEq R):=by
     refine List.ext_getElem (by simp [hm_eq]) fun r hm1 hm2 => ?_
     simp [castEq]
   have htr_mem : (ofFn (fun i : Fin t=>ofFn ((trialEq R j).1 i)),
       ofFn (trialEq R j).2) ∈ sTr_ S t ℓ cu (ofFn R):=by
     rw [hofFn_cast,splitTrials_ofFn_eq S t ℓ cu ht_pos hℓ_pos (castEq R)]
     exact List.mem_ofFn.mpr ⟨j,rfl⟩
   have hL_eval : (polyL c).eval ℓ = ℓ ^ (c+2):=by simp [polyL]
   have hU_eval : (polyU c).eval ℓ = U:=by simp [polyU,hU_eq]
   have hT_eval : (polyT c).eval ℓ = t:=by simp [polyT,ht_eq]
   have hCU_eval : (polyCoinsU c coins).eval ℓ = cu:=by simp [polyCoinsU,polyU,hcu_eq,hU_eq]
   refine ⟨(ofFn (fun i : Fin t=>ofFn ((trialEq R j).1 i)),ofFn (trialEq R j).2),
     by simpa only [hS_eval,hT_eval,hCU_eval] using htr_mem,
     n,by rw [hL_eval,← htℓ_eq];exact htℓ_le,by rw [hU_eval];exact hn_lt_U,
     iStar.val,by rw [hT_eval];exact iStar.isLt,?_⟩
   have hset : ((ofFn (fun i : Fin t=>ofFn ((trialEq R j).1 i))).map f).set iStar.val (f (ofFn x)) =
       ofFn (fun i : Fin t=>f (ofFn (update (trialEq R j).1 iStar x i))):=by
     refine List.ext_getElem (by simp) fun r hm1 hm2 => ?_
     simp only [List.length_ofFn] at hm2
     rw [List.getElem_set,List.getElem_ofFn]
     by_cases hmi : iStar.val=r
     · subst hmi;simp
     · simp only [hmi,↓reduceIte,List.getElem_map,List.getElem_ofFn]
       have hne : (⟨r,hm2⟩ : Fin t) ≠ iStar:=fun h=>hmi (congrArg Fin.val h).symm
       simp [Function.update_of_ne hne]
   rw [hset,← hcn_eq,ofFn_take_eq cn cu hcn_le_cu (trialEq R j).2]
   let z0 : Fin n → Bool:=(splitDomEquiv n t ℓ htℓ_le hℓ_pos).symm
     (update (trialEq R j).1 iStar x,fun _=>false)
   have hz0_g : yaoG c f (ofFn z0)=gOf (update (trialEq R j).1 iStar x):=by
     rw [hg_ofFn z0];simp [z0]
   have hok' : yaoG c f (inv (n,gOf (update (trialEq R j).1 iStar x),
       ofFn (splitPrefixEquiv cn cu hcn_le_cu (trialEq R j).2).1))=yaoG c f (ofFn z0):=by
     rw [hz0_g];exact (hinvOK_def _ _).mp hok
   have hi_lt : iStar.val < blkCount c (ofFn z0).length:=by
     rw [List.length_ofFn,← ht_blk];exact iStar.isLt
   have himp:=hYaoGImp _ (ofFn z0) hok' iStar.val hi_lt
   simp only [List.length_ofFn,← hℓ_eq] at himp
   have hblk : ((ofFn z0).drop (iStar.val * ℓ)).take ℓ = ofFn x:=by
     have hsb:=splitBlocks_getElem t ℓ (ofFn z0) iStar.val iStar.isLt
     rw [← hsb]
     simp only [splitBlocks_ofFn_eq n t ℓ htℓ_le hℓ_pos z0,List.getElem_ofFn]
     simp [z0]
   rw [hblk] at himp
   exact himp
 have hcard_le :
     (Finset.univ.filter fun R : Fin m → Bool =>
       f (yaoInv (ℓ,f (ofFn x),ofFn R)) ≠ f (ofFn x)).card ≤
     (Finset.univ.filter badTrial).card ^ S:=by
   have h1 : (Finset.univ.filter fun R : Fin m → Bool =>
       f (yaoInv (ℓ,f (ofFn x),ofFn R)) ≠ f (ofFn x)).card ≤
     (Finset.univ.filter fun R : Fin m → Bool =>
       ∀ j : Fin S,badTrial (trialEq R j)).card :=
     Finset.card_le_card fun R hR=>by
       simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hR ⊢
       exact hfail_imp R hR
   have h2:=card_filter_equiv trialEq
     (fun R => ∀ j : Fin S,badTrial (trialEq R j))
     (fun tr => ∀ j : Fin S,badTrial (tr j))
     (fun _=>Iff.rfl)
   rw [h2,card_filter_pi badTrial S] at h1
   exact h1
 let trSplit : ((Fin t → Fin ℓ → Bool) × (Fin cu → Bool)) ≃
     (((Fin t → Fin ℓ → Bool) × (Fin cn → Bool)) × (Fin (cu - cn) → Bool)) :=
   (Equiv.prodCongr (Equiv.refl _) (splitPrefixEquiv cn cu hcn_le_cu)).trans
     { toFun:=fun p=>((p.1,p.2.1),p.2.2)
       invFun:=fun q=>(q.1.1,(q.1.2,q.2))
       left_inv:=fun ⟨_,⟨_,_⟩⟩ => rfl
       right_inv:=fun ⟨⟨_,_⟩,_⟩ => rfl }
 have hbadTrial_card :
     (Finset.univ.filter badTrial).card =
       (Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) =>
         ¬ invOK (update q.1 iStar x) q.2).card * 2 ^ (cu - cn):=by
   have h1:=card_filter_equiv trSplit badTrial
     (fun p => ¬ invOK (update p.1.1 iStar x) p.1.2)
     (fun ⟨_,_⟩ => Iff.rfl)
   rw [h1,card_filter_fst (fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) =>
     ¬ invOK (update q.1 iStar x) q.2)]
   simp [Fintype.card_pi]
 have hbadTrial_prob :
     ((Finset.univ.filter badTrial).card : ℚ) / (2 : ℚ) ^ (t * ℓ + cu)=1 - P iStar x:=by
   have hcompl:=card_filter_add_not
     (Finset.univ : Finset ((Fin t → Fin ℓ → Bool) × (Fin cn → Bool)))
     (fun q=>invOK (update q.1 iStar x) q.2)
   have huniv_card : (Finset.univ : Finset ((Fin t → Fin ℓ → Bool) × (Fin cn → Bool))).card=2 ^ (t * ℓ + cn):=by
     simp [Fintype.card_pi,pow_add,pow_mul,Nat.mul_comm]
   rw [huniv_card] at hcompl
   have hcompl_q :
       ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) =>
         ¬ invOK (update q.1 iStar x) q.2).card : ℚ) =
       (2 : ℚ) ^ (t * ℓ + cn) -
       ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) =>
         invOK (update q.1 iStar x) q.2).card : ℚ):=by
     have : ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) =>
         invOK (update q.1 iStar x) q.2).card : ℚ) +
       ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool) =>
         ¬ invOK (update q.1 iStar x) q.2).card : ℚ)=(2 : ℚ) ^ (t * ℓ + cn):=by
       exact_mod_cast hcompl
     linarith
   have hpow : (2 : ℚ) ^ (t * ℓ + cu)=(2 : ℚ) ^ (t * ℓ + cn) * (2 : ℚ) ^ (cu - cn):=by
     rw [← pow_add];congr 1;omega
   rw [hbadTrial_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hpow,
     mul_div_mul_right _ _ (by positivity),hcompl_q,sub_div,div_self (by positivity)]
 have hfail_le_pow :
     ((Finset.univ.filter fun R : Fin m → Bool =>
       f (yaoInv (ℓ,f (ofFn x),ofFn R)) ≠ f (ofFn x)).card : ℚ) /
       (2 : ℚ) ^ m ≤ (1 - P iStar x) ^ S:=by
   have hden : (2 : ℚ) ^ m=(2 : ℚ) ^ (S * (t * ℓ + cu)):=by rw [hm_eq]
   have h1 : ((Finset.univ.filter fun R : Fin m → Bool =>
       f (yaoInv (ℓ,f (ofFn x),ofFn R)) ≠ f (ofFn x)).card : ℚ) /
       (2 : ℚ) ^ m ≤
     (((Finset.univ.filter badTrial).card : ℚ) ^ S) / (2 : ℚ) ^ (S * (t * ℓ + cu)):=by
     rw [hden]
     refine div_le_div_of_nonneg_right ?_ (by positivity)
     exact_mod_cast hcard_le
   rw [← hbadTrial_prob,div_pow,← pow_mul,Nat.mul_comm (t * ℓ + cu) S]
   exact h1
 have h0_sub : (0 : ℚ) ≤ 1 - P iStar x:=by rw [← hbadTrial_prob];positivity
 exact yao_stepB_pow_bound c k n ℓ t U S hℓ_pos ht_pos hn_pos hn_lt_U hS_eq (P iStar x) _ h0_sub hiStar hfail_le_pow
open scoped Classical in
lemma yao_step0_succ_invOK
  (f : List Bool → List Bool) (c k n ℓ t cn : ℕ)
  (inv : ℕ × List Bool × List Bool → List Bool)
  (invOK : (Fin t → Fin ℓ → Bool) → (Fin cn → Bool) → Prop)
  (hinvOK_def : ∀ xs rg,invOK xs rg ↔
   let gOf:=encB (ofFn fun i : Fin t=>f (ofFn (xs i)))
   yaoG c f (inv (n,gOf,ofFn rg))=gOf)
  (hℓ_eq : ℓ = ell c n) (ht_blk : t=blkCount c n)
  (hℓ_pos : 1 ≤ ℓ) (htℓ_le : t * ℓ ≤ n)
  (hsucc : 1 / (n : ℚ) ^ k ≤
   ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin cn → Bool) =>
    let y:=yaoG c f (ofFn z.1);yaoG c f (inv (n,y,ofFn z.2))=y).card : ℚ) /
    (2 : ℚ) ^ (n+cn)) :
  1 / (n : ℚ) ^ k ≤
   ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool)=>invOK q.1 q.2).card : ℚ) /
    (2 : ℚ) ^ (t * ℓ + cn):=by
 let gOf : (Fin t → Fin ℓ → Bool) → List Bool :=
  fun xs=>encB (ofFn fun i : Fin t=>f (ofFn (xs i)))
 have hg_ofFn : ∀ z : Fin n → Bool,
   yaoG c f (ofFn z)=gOf (splitDomEquiv n t ℓ htℓ_le hℓ_pos z).1:=by
  intro z
  simp only [yaoG,List.length_ofFn,← hℓ_eq,← ht_blk]
  rw [splitBlocks_ofFn_eq n t ℓ htℓ_le hℓ_pos z,List.map_ofFn]
  rfl
 let domEq : ((Fin n → Bool) × (Fin cn → Bool)) ≃
   (((Fin t → Fin ℓ → Bool) × (Fin cn → Bool)) × (Fin (n - t * ℓ) → Bool)) :=
  (Equiv.prodCongr (splitDomEquiv n t ℓ htℓ_le hℓ_pos) (Equiv.refl _)).trans
   { toFun:=fun p=>((p.1.1,p.2),p.1.2), invFun:=fun q=>((q.1.1,q.2),q.1.2), left_inv:=fun ⟨⟨_,_⟩,_⟩ => rfl, right_inv:=fun ⟨⟨_,_⟩,_⟩ => rfl }
 have hcard_eq :
   (Finset.univ.filter fun z : (Fin n → Bool) × (Fin cn → Bool) =>
    let y:=yaoG c f (ofFn z.1);yaoG c f (inv (n,y,ofFn z.2))=y).card =
   (Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool)=>invOK q.1 q.2).card * 2 ^ (n - t * ℓ):=by
  have h1:=card_filter_equiv domEq
   (fun z=>let y:=yaoG c f (ofFn z.1);yaoG c f (inv (n,y,ofFn z.2))=y)
   (fun p=>invOK p.1.1 p.1.2)
   (fun ⟨z,rg⟩ => by
    simp only [domEq,Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.refl_apply,
     Equiv.coe_fn_mk,Prod.map_apply,hg_ofFn z]
    exact (hinvOK_def _ _).symm)
  rw [h1,card_filter_fst (fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool)=>invOK q.1 q.2)]
  simp [Fintype.card_pi]
 have hpow : (2 : ℚ) ^ (n+cn)=(2 : ℚ) ^ (t * ℓ + cn) * (2 : ℚ) ^ (n - t * ℓ):=by
  rw [← pow_add];congr 1;omega
 have hcast : ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin cn → Bool) =>
   let y:=yaoG c f (ofFn z.1);yaoG c f (inv (n,y,ofFn z.2))=y).card : ℚ) =
  ((Finset.univ.filter fun q : (Fin t → Fin ℓ → Bool) × (Fin cn → Bool)=>invOK q.1 q.2).card : ℚ) *
   (2 : ℚ) ^ (n - t * ℓ):=by exact_mod_cast hcard_eq
 rw [hcast,hpow,mul_div_mul_right _ _ (by positivity)] at hsucc
 exact hsucc
lemma yao_stepC_combine
   (f : List Bool → List Bool) (c ℓ m : ℕ) (hℓ_pos : 1 ≤ ℓ)
   (yaoInv : ℕ × List Bool × List Bool → List Bool)
   (Pbad : (Fin ℓ → Bool) → Prop) [DecidablePred Pbad]
   (hBAD_le : ((Finset.univ.filter Pbad).card : ℚ) / (2 : ℚ) ^ ℓ ≤ 1 / (2 * (ℓ : ℚ) ^ c))
   (hGOOD_fail : ∀ x : Fin ℓ → Bool,¬ Pbad x →
     ((Finset.univ.filter fun R : Fin m → Bool =>
       f (yaoInv (ℓ,f (ofFn x),ofFn R)) ≠ f (ofFn x)).card : ℚ) /
       (2 : ℚ) ^ m < 1 / (2 * (ℓ : ℚ) ^ c)) :
   ((Finset.univ.filter fun z : (Fin ℓ → Bool) × (Fin m → Bool) =>
     let y:=f (ofFn z.1);f (yaoInv (ℓ,y,ofFn z.2)) ≠ y).card : ℚ) /
     (2 : ℚ) ^ (ℓ + m) < 1 / (ℓ : ℚ) ^ c:=by
 let BAD : Finset (Fin ℓ → Bool):=Finset.univ.filter Pbad
 let GOOD : Finset (Fin ℓ → Bool):=Finset.univ.filter fun x => ¬ Pbad x
 let failOn : (Fin ℓ → Bool) → ℚ := fun x =>
   ((Finset.univ.filter fun R : Fin m → Bool =>
     f (yaoInv (ℓ,f (ofFn x),ofFn R)) ≠ f (ofFn x)).card : ℚ) / (2 : ℚ) ^ m
 have h2ℓ_pos : (0 : ℚ) < (2 : ℚ) ^ ℓ := by positivity
 have hGB_card : GOOD.card+BAD.card=2 ^ ℓ := by
   have h1:=card_filter_add_not (Finset.univ : Finset (Fin ℓ → Bool)) Pbad
   simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h1
   change BAD.card+GOOD.card=2 ^ ℓ at h1;omega
 have hGOOD_nonempty : GOOD.Nonempty:=by
   by_contra hemp;rw [Finset.not_nonempty_iff_eq_empty] at hemp
   have hbad_all : BAD.card=2 ^ ℓ := by rw [hemp,Finset.card_empty,Nat.zero_add] at hGB_card;exact hGB_card
   have h1 : (BAD.card : ℚ) / (2 : ℚ) ^ ℓ = 1:=by
     rw [hbad_all,Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity)]
   have h2 : 1 / (2 * (ℓ : ℚ) ^ c) ≤ 1 / 2:=by
     have : (1 : ℚ) ≤ (ℓ : ℚ) ^ c:=by exact_mod_cast Nat.one_le_pow c ℓ hℓ_pos
     rw [one_div_le_one_div (by positivity) (by norm_num)];linarith
   linarith
 have htotal_eq :
     ((Finset.univ.filter fun z : (Fin ℓ → Bool) × (Fin m → Bool) =>
       let y:=f (ofFn z.1);f (yaoInv (ℓ,y,ofFn z.2)) ≠ y).card : ℚ) /
       (2 : ℚ) ^ (ℓ + m) =
     (∑ x : Fin ℓ → Bool,failOn x) / (2 : ℚ) ^ ℓ := by
   have hfiber :
       (Finset.univ.filter fun z : (Fin ℓ → Bool) × (Fin m → Bool) =>
         let y:=f (ofFn z.1);f (yaoInv (ℓ,y,ofFn z.2)) ≠ y).card =
       ∑ x : Fin ℓ → Bool,(Finset.univ.filter fun R : Fin m → Bool =>
         f (yaoInv (ℓ,f (ofFn x),ofFn R)) ≠ f (ofFn x)).card:=by
     have hbi : (Finset.univ.filter fun z : (Fin ℓ → Bool) × (Fin m → Bool) =>
         let y:=f (ofFn z.1);f (yaoInv (ℓ,y,ofFn z.2)) ≠ y) =
       (Finset.univ : Finset (Fin ℓ → Bool)).biUnion (fun x =>
         (Finset.univ.filter fun R : Fin m → Bool =>
           f (yaoInv (ℓ,f (ofFn x),ofFn R)) ≠ f (ofFn x)).image (fun R=>(x,R))):=by
       ext ⟨x,R⟩;simp
     rw [hbi,Finset.card_biUnion]
     · refine Finset.sum_congr rfl fun x _=>Finset.card_image_of_injective _ (fun _ _ h=>(Prod.mk.inj h).2)
     · intro x₁ _ x₂ _ hne
       change Disjoint _ _
       rw [Finset.disjoint_left];intro p hp1 hp2
       simp only [Finset.mem_image] at hp1 hp2
       rcases hp1 with ⟨_,_,rfl⟩;rcases hp2 with ⟨_,_,h2⟩
       exact hne (Prod.mk.inj h2).1.symm
   rw [hfiber,Nat.cast_sum,pow_add]
   simp only [failOn,← Finset.sum_div,div_div,mul_comm ((2 : ℚ) ^ ℓ)]
 have hsplit_sum : ∑ x : Fin ℓ → Bool,failOn x=(∑ x ∈ BAD,failOn x)+(∑ x ∈ GOOD,failOn x):=by
   have hdisj : Disjoint BAD GOOD:=by
     rw [Finset.disjoint_left];intro x hx1 hx2
     simp only [BAD,GOOD,Finset.mem_filter,Finset.mem_univ,true_and] at hx1 hx2
     exact hx2 hx1
   have hunion : BAD ∪ GOOD=Finset.univ:=by
     ext x;simp only [BAD,GOOD,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
     exact em _
   rw [← hunion,Finset.sum_union hdisj]
 have hfail_le1 : ∀ x : Fin ℓ → Bool,failOn x ≤ 1:=by
   intro x;dsimp [failOn]
   rw [div_le_one (by positivity)]
   have : (Finset.univ.filter fun R : Fin m → Bool =>
       f (yaoInv (ℓ,f (ofFn x),ofFn R)) ≠ f (ofFn x)).card ≤ 2 ^ m:=by
     have:=Finset.card_filter_le (Finset.univ : Finset (Fin m → Bool))
       (fun R=>f (yaoInv (ℓ,f (ofFn x),ofFn R)) ≠ f (ofFn x))
     simpa [Fintype.card_pi] using this
   exact_mod_cast this
 have hsum_BAD : (∑ x ∈ BAD,failOn x) / (2 : ℚ) ^ ℓ ≤ 1 / (2 * (ℓ : ℚ) ^ c):=by
   have h1 : ∑ x ∈ BAD,failOn x ≤ (BAD.card : ℚ):=by
     calc ∑ x ∈ BAD,failOn x ≤ ∑ _x ∈ BAD,(1 : ℚ):=Finset.sum_le_sum fun x _=>hfail_le1 x
       _=(BAD.card : ℚ):=by simp
   exact le_trans (div_le_div_of_nonneg_right h1 (le_of_lt h2ℓ_pos)) hBAD_le
 have hsum_GOOD : (∑ x ∈ GOOD,failOn x) / (2 : ℚ) ^ ℓ < 1 / (2 * (ℓ : ℚ) ^ c):=by
   have h1 : ∑ x ∈ GOOD,failOn x < (GOOD.card : ℚ) * (1 / (2 * (ℓ : ℚ) ^ c)):=by
     calc ∑ x ∈ GOOD,failOn x < ∑ _x ∈ GOOD,(1 / (2 * (ℓ : ℚ) ^ c)) :=
           Finset.sum_lt_sum_of_nonempty hGOOD_nonempty fun x hx=>by
             simp only [GOOD,Finset.mem_filter,Finset.mem_univ,true_and] at hx
             exact hGOOD_fail x hx
       _=(GOOD.card : ℚ) * (1 / (2 * (ℓ : ℚ) ^ c)):=by simp
   have h2 : (GOOD.card : ℚ) / (2 : ℚ) ^ ℓ ≤ 1:=by
     rw [div_le_one h2ℓ_pos]
     have : GOOD.card ≤ 2 ^ ℓ := by omega
     exact_mod_cast this
   calc (∑ x ∈ GOOD,failOn x) / (2 : ℚ) ^ ℓ
       < ((GOOD.card : ℚ) * (1 / (2 * (ℓ : ℚ) ^ c))) / (2 : ℚ) ^ ℓ :=
         div_lt_div_of_pos_right h1 h2ℓ_pos
     _=((GOOD.card : ℚ) / (2 : ℚ) ^ ℓ) * (1 / (2 * (ℓ : ℚ) ^ c)):=by ring
     _ ≤ 1 * (1 / (2 * (ℓ : ℚ) ^ c)):=mul_le_mul_of_nonneg_right h2 (by positivity)
     _=1 / (2 * (ℓ : ℚ) ^ c):=one_mul _
 rw [htotal_eq,hsplit_sum,add_div]
 have hhalf : 1 / (2 * (ℓ : ℚ) ^ c)+1 / (2 * (ℓ : ℚ) ^ c)=1 / (ℓ : ℚ) ^ c:=by ring
 linarith
open scoped Classical in
lemma yao_amplification_core
  (f : List Bool → List Bool) (c : ℕ)
  (inv : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ)
  (k : ℕ)
  (yaoInv : ℕ × List Bool × List Bool → List Bool)
  (hYaoSpec : ∀ (ℓ : ℕ) (y r : List Bool),1 ≤ ℓ →
   (∃ tr ∈ sTr_ ((polyS c k).eval ℓ) ((polyT c).eval ℓ) ℓ ((polyCoinsU c coins).eval ℓ) r,
    ∃ n,(polyL c).eval ℓ ≤ n ∧ n < (polyU c).eval ℓ ∧
    ∃ i < (polyT c).eval ℓ,
     f (((inv (n,encB ((tr.1.map f).set i y),tr.2.take (coins.eval n))).drop (i * ℓ)).take ℓ)=y) →
   f (yaoInv (ℓ,y,r))=y)
  (hYaoGImp : ∀ (z' z : List Bool),yaoG c f z' = yaoG c f z →
   ∀ i < blkCount c z.length,
    f ((z'.drop (i * ell c z.length)).take (ell c z.length)) =
    f ((z.drop (i * ell c z.length)).take (ell c z.length)))
  (hweak_inv : ∃ N_w : ℕ,∀ ℓ ≥ N_w,
   1 / (ℓ : ℚ) ^ c ≤
    ((Finset.univ.filter fun z : (Fin ℓ → Bool) × (Fin ((coinsF c k coins).eval ℓ) → Bool) =>
     let y:=f (ofFn z.1)
     f (yaoInv (ℓ,y,ofFn z.2)) ≠ y).card : ℚ) / (2 : ℚ) ^ (ℓ + (coinsF c k coins).eval ℓ)) :
  ∃ N : ℕ,0 < N ∧ ∀ n ≥ N,
   ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
    let y:=yaoG c f (ofFn z.1)
    yaoG c f (inv (n,y,ofFn z.2))=y).card : ℚ) / (2 : ℚ) ^ (n+coins.eval n) < 1 / (n : ℚ) ^ k:=by
 obtain ⟨N_w,hNw⟩ := hweak_inv
 obtain ⟨L₀,hL₀1,hL₀⟩ := exists_poly_lt_two_pow_half ((c+2) * k)
 refine ⟨max ((max N_w L₀) ^ (c+2)) 1,by omega,?_⟩
 by_contra hcontra
 push Not at hcontra
 obtain ⟨n,hnN,hsucc⟩ := hcontra
 have hℓ_spec:=ell_spec c n
 have hℓ_ge : max N_w L₀ ≤ ell c n:=by
  by_contra hlt;push Not at hlt
  have h1 : ell c n+1 ≤ max N_w L₀ := hlt
  have h2 : (ell c n+1) ^ (c+2) ≤ (max N_w L₀) ^ (c+2):=Nat.pow_le_pow_left h1 (c+2)
  have h3 : (max N_w L₀) ^ (c+2) ≤ n:=le_trans (le_max_left _ _) hnN
  have h4 : n < (ell c n+1) ^ (c+2):=hℓ_spec.2
  omega
 have hℓ_Nw : N_w ≤ ell c n:=le_trans (le_max_left _ _) hℓ_ge
 have hℓ_L₀ : L₀ ≤ ell c n:=le_trans (le_max_right _ _) hℓ_ge
 have hℓ_pos : 1 ≤ ell c n:=le_trans hL₀1 hℓ_L₀
 have hn_pos : 1 ≤ n:=le_trans (le_max_right _ _) hnN
 have hweak_n:=hNw (ell c n) hℓ_Nw
 have hpoly_n:=hL₀ (ell c n) hℓ_L₀
 have htℓ_eq0:=blkCount_mul_ell c n
 have htℓ_le0:=blkCount_mul_ell_le c n
 have ht_eq0 : blkCount c n=(ell c n) ^ (c+1):=rfl
 generalize hℓ_eq : ell c n = ℓ at hℓ_spec hℓ_pos hweak_n hpoly_n htℓ_eq0 htℓ_le0 ht_eq0
 generalize ht_blk : blkCount c n=t at htℓ_eq0 htℓ_le0 ht_eq0
 generalize hcn_eq : coins.eval n=cn at hsucc
 generalize hU_eq : (ℓ + 1) ^ (c+2)=U
 generalize hcu_eq : coins.eval U=cu
 generalize hS_eval : (polyS c k).eval ℓ = S
 generalize hm_eval : (coinsF c k coins).eval ℓ = m at hweak_n
 have ht_pos : 1 ≤ t:=by rw [ht_eq0];exact Nat.one_le_pow _ _ hℓ_pos
 have hn_lt_U : n < U:=by rw [← hU_eq];exact hℓ_spec.2
 have hcn_le_cu : cn ≤ cu:=by rw [← hcn_eq,← hcu_eq];exact poly_eval_mono coins (Nat.le_of_lt hn_lt_U)
 have hfinish : ∀ (invOK : (Fin t → Fin ℓ → Bool) → (Fin cn → Bool) → Prop),
   (∀ xs rg,invOK xs rg ↔
    let gOf:=encB (ofFn fun i : Fin t=>f (ofFn (xs i)))
    yaoG c f (inv (n,gOf,ofFn rg))=gOf) → False:=by
  intro invOK hinvOK_def
  have hsucc_invOK:=yao_step0_succ_invOK f c k n ℓ t cn inv invOK hinvOK_def hℓ_eq.symm ht_blk.symm hℓ_pos htℓ_le0 hsucc
  have hBAD_le:=yao_stepA_bad_bound c k n ℓ t cn hℓ_pos ht_eq0 hn_pos hℓ_spec.2 hpoly_n invOK hsucc_invOK
  have hS_eq : S=2 * t * U ^ k * (c * ℓ + 2):=by
   rw [← hS_eval]
   simp only [polyS,polyT,polyU,eval_mul,eval_add,eval_pow,
    eval_C,eval_X,eval_one,ht_eq0,hU_eq]
  have hm_eq : m=S * (t * ℓ + cu):=by
   rw [← hm_eval]
   simp only [coinsF,polyL,polyCoinsU,polyU,eval_mul,eval_add,
    eval_pow,eval_X,eval_one,Polynomial.eval_comp,hS_eval,hU_eq,hcu_eq,htℓ_eq0]
  have htotal_lt:=yao_stepC_combine f c ℓ m hℓ_pos yaoInv _ hBAD_le
   fun x hx=>yao_stepB_good_fail f c k n ℓ t U cn cu S m inv coins yaoInv invOK hinvOK_def
    hℓ_pos ht_eq0 ht_pos htℓ_eq0 htℓ_le0 hU_eq.symm hn_pos hn_lt_U hcn_eq.symm hcu_eq.symm
    hcn_le_cu hS_eq hS_eval hm_eq hYaoSpec hYaoGImp hℓ_eq.symm ht_blk.symm x (not_lt.mp hx)
  exact absurd (lt_of_le_of_lt hweak_n htotal_lt) (lt_irrefl _)
 exact hfinish _ (fun _ _=>Iff.rfl)
lemma splitBlocksPad_length (t ℓ : ℕ) (r : List Bool) :
  (sBP_ t ℓ r).1.length=t:=by
 induction t generalizing r with
 | zero=>rfl
 | succ t ih=>simp [sBP_,ih]
lemma splitTrials_blk_len (S t ℓ cu : ℕ) (r : List Bool) :
   ∀ q ∈ sTr_ S t ℓ cu r,q.1.length=t:=by
 induction S generalizing r with
 | zero=>intro q hq;simp [sTr_] at hq
 | succ S ih =>
   intro q hq
   simp only [sTr_,List.mem_cons] at hq
   rcases hq with rfl | hmem
   · exact splitBlocksPad_length t ℓ r
   · exact ih _ q hmem
lemma tagMap_pairBlocks (f : List Bool → List Bool) (coins : Polynomial ℕ)
   (L D : ℕ) (rest : List (List Bool)) :
   tMp_ f (encB (pBk_ coins L D++rest)) =
     encB ((List.range D).flatMap fun d =>
       [rp (L+d),rep (coins.eval (L+d)) true]) ++
     tMp_ f (encB rest):=by
 rw [pairBlocks_eq_flatMap]
 have hmap : ((List.range D).flatMap fun d =>
     [false::rp (L+d),false::rep (coins.eval (L+d)) true]) =
   ((List.range D).flatMap fun d =>
     [rp (L+d),rep (coins.eval (L+d)) true]).map (false :: ·):=by
   rw [List.map_flatMap];refine List.flatMap_congr fun d _=>by simp
 rw [hmap,tagMap_encodeBlocks_false]
lemma tagMap_trials (f : List Bool → List Bool)
   (trs : List (List (List Bool) × List Bool)) :
   tMp_ f (encB (trs.flatMap fun q=>q.1.map (true :: ·)++[false::q.2])) =
     encB (trs.flatMap fun q=>q.1.map f++[q.2]):=by
 induction trs with
 | nil=>rfl
 | cons tr rest ih =>
   rcases tr with ⟨xs,rg⟩
   simp only [List.flatMap_cons,aA_,List.singleton_append]
   rw [tagMap_encodeBlocks_true,tagMap_encodeBlocks_step,ih]
   simp [encB]
noncomputable def yaoInv (f : List Bool → List Bool)
  (inv : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ) (c k : ℕ) :
  ℕ × List Bool × List Bool → List Bool :=
 iCk_ f ∘ iRn_ inv ∘ iEx_ ∘ tMp_ f ∘ iPr_ c k coins
lemma yaoInv_polyTime (f : List Bool → List Bool)
  (inv : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ) (c k : ℕ)
  (hf : Nonempty (TM2ComputableInPolyTime id id f))
  (hinv : Nonempty (TM2ComputableInPolyTime yaoEnc id inv)) :
  Nonempty (TM2ComputableInPolyTime yaoEnc id (yaoInv f inv coins c k)):=by
 rcases hf with ⟨hf⟩;rcases hinv with ⟨hinv⟩
 rcases tm2_invPrep c k coins with ⟨h1⟩
 rcases tm2_tagMap hf with ⟨h2⟩
 rcases tm2_invExpand with ⟨h3⟩
 rcases tm2_invRun hinv with ⟨h4⟩
 rcases tm2_invCheck hf with ⟨h5⟩
 rcases tm2_comp h1 h2 with ⟨h12⟩
 rcases tm2_comp h12 h3 with ⟨h123⟩
 rcases tm2_comp h123 h4 with ⟨h1234⟩
 exact tm2_comp h1234 h5
lemma yaoInv_succeeds_of_exists (f : List Bool → List Bool)
   (inv : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ) (c k : ℕ)
   (ℓ : ℕ) (y r : List Bool) (hℓ : 1 ≤ ℓ)
   (hex : ∃ tr ∈ sTr_ ((polyS c k).eval ℓ) ((polyT c).eval ℓ) ℓ ((polyCoinsU c coins).eval ℓ) r,
     ∃ n,(polyL c).eval ℓ ≤ n ∧ n < (polyU c).eval ℓ ∧
     ∃ i < (polyT c).eval ℓ,
       f (((inv (n,encB ((tr.1.map f).set i y),tr.2.take (coins.eval n))).drop (i * ℓ)).take ℓ)=y) :
   f (yaoInv f inv coins c k (ℓ,y,r))=y:=by
 cases ℓ with
 | zero=>omega
 | succ ℓ' =>
   set ℓ := ℓ' + 1
   let L:=(polyL c).eval ℓ
   let D:=(polyDiff c).eval ℓ
   let t:=(polyT c).eval ℓ
   let S:=(polyS c k).eval ℓ
   let cu:=(polyCoinsU c coins).eval ℓ
   let ps : List (ℕ × ℕ):=(List.range D).map fun d=>(L+d,coins.eval (L+d))
   let trs0:=sTr_ S t ℓ cu r
   let trs : List (List (List Bool) × List Bool):=trs0.map fun q=>(q.1.map f,q.2)
   have hprep : iPr_ c k coins (ℓ,y,r) =
       encB ([false::rep ℓ true,false::rp t,
         false::y,false::rp D]++pBk_ coins L D ++
         (trs0.flatMap fun q=>q.1.map (true :: ·)++[false::q.2])):=rfl
   have htag : tMp_ f (iPr_ c k coins (ℓ,y,r)) =
       encB ([rep ℓ true,rp t,y,rp D] ++
         (ps.flatMap fun p=>[rp p.1,rp p.2]) ++
         (trs.flatMap fun q=>q.1++[q.2])):=by
     rw [hprep,aA_]
     have hhdr : [false::rep ℓ true,false::rp t,
         false::y,false::rp D] =
       [rep ℓ true,rp t,y,rp D].map (false :: ·):=rfl
     rw [hhdr,tagMap_encodeBlocks_false,tagMap_pairBlocks,tagMap_trials]
     have hps : ((List.range D).flatMap fun d =>
         [rp (L+d),rep (coins.eval (L+d)) true]) =
       (ps.flatMap fun p=>[rp p.1,rp p.2]):=by
       simp [ps,List.flatMap_map]
     have htrs : (trs0.flatMap fun q=>q.1.map f++[q.2])=(trs.flatMap fun q=>q.1++[q.2]):=by
       simp [trs,List.flatMap_map]
     rw [hps,htrs]
     simp [encB]
   let qs : List (ℕ × ℕ × List Bool × List Bool) :=
     trs.flatMap fun tr=>ps.flatMap fun p=>(List.range tr.1.length).map fun j =>
       (j * ℓ,p.1,encB (tr.1.set j y),tr.2.take p.2)
   have hexp : iEx_ (tMp_ f (iPr_ c k coins (ℓ,y,r))) =
       encB ([rep ℓ true,y] ++
         qs.flatMap fun q=>[rp q.1,rp q.2.1,q.2.2.1,q.2.2.2]):=by
     rw [htag,iEx_]
     simp only [cA_,nA_]
     have h1 : scB [] (encB (rep ℓ true::rp t::y::rp D ::
         ((ps.flatMap fun p=>[rp p.1,rp p.2])++(trs.flatMap fun q=>q.1++[q.2])))) =
         some (rep ℓ true,encB (rp t::y::rp D ::
         ((ps.flatMap fun p=>[rp p.1,rp p.2])++(trs.flatMap fun q=>q.1++[q.2])))):=by
       simpa [encB] using scBD [] (rep ℓ true) _
     have h2 : scB [] (encB (rp t::y::rp D ::
         ((ps.flatMap fun p=>[rp p.1,rp p.2])++(trs.flatMap fun q=>q.1++[q.2])))) =
         some (rp t,encB (y::rp D ::
         ((ps.flatMap fun p=>[rp p.1,rp p.2])++(trs.flatMap fun q=>q.1++[q.2])))):=by
       simpa [encB] using scBD [] (rp t) _
     have h3 : scB [] (encB (y::rp D ::
         ((ps.flatMap fun p=>[rp p.1,rp p.2])++(trs.flatMap fun q=>q.1++[q.2])))) =
         some (y,encB (rp D ::
         ((ps.flatMap fun p=>[rp p.1,rp p.2])++(trs.flatMap fun q=>q.1++[q.2])))):=by
       simpa [encB] using scBD [] y _
     have h4 : scB [] (encB (rp D ::
         ((ps.flatMap fun p=>[rp p.1,rp p.2])++(trs.flatMap fun q=>q.1++[q.2])))) =
         some (rp D,encB
         ((ps.flatMap fun p=>[rp p.1,rp p.2])++(trs.flatMap fun q=>q.1++[q.2]))):=by
       simpa [encB] using scBD [] (rp D) _
     rw [h1];dsimp only;rw [h2];dsimp only;rw [h3];dsimp only;rw [h4];dsimp only
     simp only [lP_]
     have hDps : D=ps.length:=by simp [ps]
     rw [hDps,takePairs_encodeBlocks ps (trs.flatMap fun q=>q.1++[q.2])];dsimp only
     have htrs_len : ∀ q ∈ trs,q.1.length=t:=by
       intro q hq
       simp only [trs,List.mem_map] at hq
       rcases hq with ⟨q0,hq0,rfl⟩
       simp [splitTrials_blk_len S t ℓ cu r q0 hq0]
     rw [invExpandLoop_encodeBlocks ℓ t y ps trs htrs_len]
     simp [encB,qs]
   let cands : List (List Bool):=qs.map fun q=>((inv (q.2.1,q.2.2.1,q.2.2.2)).drop q.1).take ℓ
   have hyao : yaoInv f inv coins c k (ℓ,y,r)=(cands.find? fun x' => f x' == y).getD []:=by
     simp only [yaoInv,Function.comp_apply,hexp,invRun_encodeBlocks,invCheck_encodeBlocks,cands]
   rw [hyao]
   rcases hex with ⟨tr0,htr0,n,hnL,hnU,i,hi,hfx⟩
   have hLD : L+D=(polyU c).eval ℓ := polyL_add_polyDiff c ℓ
   have hn_mem : (n,coins.eval n) ∈ ps:=by
     simp only [ps,List.mem_map,List.mem_range]
     refine ⟨n - L,by omega,?_⟩
     have hadd : L+(n - L)=n:=by omega
     rw [hadd]
   have htr_mem : (tr0.1.map f,tr0.2) ∈ trs:=List.mem_map.mpr ⟨tr0,htr0,rfl⟩
   have hi_mem : i ∈ List.range (tr0.1.map f).length:=by
     simp only [List.mem_range,List.length_map,splitTrials_blk_len S t ℓ cu r tr0 htr0]
     exact hi
   have hq_mem : (i * ℓ,n,encB ((tr0.1.map f).set i y),tr0.2.take (coins.eval n)) ∈ qs:=by
     simp only [qs,List.mem_flatMap,List.mem_map]
     exact ⟨(tr0.1.map f,tr0.2),htr_mem,(n,coins.eval n),hn_mem,i,hi_mem,rfl⟩
   have hc_mem : ((inv (n,encB ((tr0.1.map f).set i y),tr0.2.take (coins.eval n))).drop (i * ℓ)).take ℓ ∈ cands :=
     List.mem_map.mpr ⟨_,hq_mem,rfl⟩
   cases hfind : cands.find? (fun x' => f x' == y) with
   | none =>
     have hbad:=List.find?_eq_none.mp hfind _ hc_mem
     simp [hfx] at hbad
   | some w =>
     have hw:=List.find?_some hfind
     simp only [beq_iff_eq] at hw
     simpa using hw
end YaoAmp
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2.H2 := by
 unfold OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2.H2
 dsimp only
 intro f c hf hweak
 refine ⟨YaoAmp.yaoG c f, YaoAmp.yaoG_polyTime c hf, fun inv coins hinv k => ?_⟩
 exact YaoAmp.yao_amplification_core f c inv coins k (YaoAmp.yaoInv f inv coins c k)
  (YaoAmp.yaoInv_succeeds_of_exists f inv coins c k)
  (fun z' z heq => (YaoAmp.yaoG_eq_imp c f z' z heq).2.2)
  (hweak (YaoAmp.yaoInv f inv coins c k) (YaoAmp.coinsF c k coins)
   (YaoAmp.yaoInv_polyTime f inv coins c k hf hinv))
