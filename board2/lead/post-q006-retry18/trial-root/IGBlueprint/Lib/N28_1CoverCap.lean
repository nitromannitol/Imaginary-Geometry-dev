import IGBlueprint.Lib.N28_1RepeatStop

/-! Enumerate successive capped repeat stops on a single conull event.
The local geometric rule is needed only at actual finite record stops,
so no uncountable almost-sure intersection is used. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N28_1CoverCap

open IGBlueprint IGBlueprint.Lib.N21_3
open IGBlueprint.Lib.N28_1RepeatStop IGBlueprint.Lib.N28_1CollisionGap

theorem covers_at_cap {p : Seed} (hp : p.good) (hq : p.q<4)
    (Closes Rule : PlaneRay→ℝ→Prop) (Next : PlaneRay→ℝ→ℝ→Prop)
    (hlocal : ∀ τ,RecordStop p.rayLaw PlaneRay.past τ →
      ∀ᵐ a∂p.rayLaw,Closes a (τ a)→Rule a (τ a) ∧
        ((∃ t,∃ u∈Ico (τ a) t,a.η u=a.η t)→∃ t,Next a (τ a) t))
    (hRead : ∀ a x t,Next a x t→InjOn a.η (Ico x t) ∧
      (∃ u∈Ioo x t,a.η u=a.η t) ∧ Closes a t)
    (τ : PlaneRay→ℝ) (hτ : RecordStop p.rayLaw PlaneRay.past τ) (T : ℝ) :
    ∀ᵐ a∂p.rayLaw,Closes a (τ a)→τ a≤T→
      ∃ n : ℕ,∃ c : ℕ→ℝ,c 0=τ a ∧ c n≤T ∧
        (∀ i<n,Next a (c i) (c (i+1))) ∧
        (∀ i≤n,Rule a (c i)) ∧ InjOn a.η (Icc (c n) T) := by
  let σ : ℕ→PlaneRay→ℝ := Nat.rec τ (fun _ f a=>repeatStop a (f a) T)
  have hσ (n : ℕ) : RecordStop p.rayLaw PlaneRay.past (σ n) := by
    induction n with
    | zero => exact hτ
    | succ n ih => exact recordStop_repeatStop hp hq ih T
  have hL := ae_all_iff.2 fun n=>hlocal (σ n) (hσ n)
  have hLift := N23_1.ae_simple_logLift_rayLaw hp hq
  filter_upwards [hL,hLift] with a hL ⟨l,hl,hi,he⟩ hC hT
  let c (n : ℕ) := σ n a
  have hc0 : c 0=τ a := rfl
  have hcS (n : ℕ) : c (n+1)=repeatStop a (c n) T := rfl
  obtain ⟨δ,hδ,hgap⟩ := exists_collision_gap (η:=a.η) (s:=τ a) (T:=T)
    hl.continuousOn hi.injOn (fun t _=>he t)
  have hstep (i : ℕ) (hci : c i∈Icc (τ a) T) (hClose : Closes a (c i))
      (hbad : ¬InjOn a.η (Icc (c i) T)) :
      c (i+1)∈Icc (τ a) T ∧ Closes a (c (i+1)) ∧
        Next a (c i) (c (i+1)) ∧ c i+δ≤c (i+1) := by
    unfold Set.InjOn at hbad
    push_neg at hbad
    obtain ⟨u,hu,v,hv,hEq,hne⟩ := hbad
    have hrep : ∃ t∈Icc (c i) T,∃ w∈Ico (c i) t,a.η w=a.η t := by
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · exact ⟨v,hv,u,⟨hu.1,hlt⟩,hEq⟩
      · exact ⟨u,hu,v,⟨hv.1,hlt⟩,hEq.symm⟩
    obtain ⟨v,hv,w,hw,hEq⟩ := hrep
    obtain ⟨t,ht⟩ := (hL i hClose).2 ⟨v,w,hw,hEq⟩
    obtain ⟨hI,⟨r,hr,heq⟩,hClose'⟩ := hRead a (c i) t ht
    have htT : t≤T := by
      by_contra h
      have hvt : v<t := hv.2.trans_lt (lt_of_not_ge h)
      exact hw.2.ne (hI ⟨hw.1,hw.2.trans hvt⟩ ⟨hv.1,hvt⟩ hEq)
    have hfirst : FirstRepeatBy a (c i) T t :=
      ⟨⟨(hr.1.trans hr.2).le,htT⟩,hI,r,⟨hr.1.le,hr.2⟩,heq⟩
    have hct : c (i+1)=t := (hcS i).trans (repeatStop_eq_of_first hfirst)
    have htt : t∈Icc (τ a) T := ⟨hci.1.trans hfirst.1.1,htT⟩
    have hrr : r∈Icc (τ a) T := ⟨hci.1.trans hr.1.le,hr.2.le.trans htT⟩
    rw [hct]
    exact ⟨htt,hClose',ht,(add_le_add_left hr.1.le δ).trans (hgap r hrr t htt hr.2 heq)⟩
  let End (i : ℕ) := InjOn a.η (Icc (c i) T)
  have hEnd : ∃ n,End n := by
    by_contra hn
    push_neg at hn
    have hInv (i : ℕ) : c i∈Icc (τ a) T ∧ Closes a (c i) ∧ (τ a)+(i:ℝ)*δ≤c i := by
      induction i with
      | zero => exact ⟨by rw [hc0]; exact ⟨le_rfl,hT⟩,by simpa only [hc0] using hC,by simp [hc0]⟩
      | succ i ih =>
        have hs := hstep i ih.1 ih.2.1 (hn i)
        refine ⟨hs.1,hs.2.1,?_⟩
        push_cast
        linarith [ih.2.2,hs.2.2.2]
    obtain ⟨N,hN⟩ := exists_nat_gt ((T-τ a)/δ)
    have hmul := (div_lt_iff₀ hδ).1 hN
    linarith [(hInv N).1.2,(hInv N).2.2]
  let n := Nat.find hEnd
  have hInv (i : ℕ) (hi : i≤n) : c i∈Icc (τ a) T ∧ Closes a (c i) := by
    induction i with
    | zero => exact ⟨by rw [hc0]; exact ⟨le_rfl,hT⟩,by simpa only [hc0] using hC⟩
    | succ i ih =>
      have hprev := ih (Nat.le_of_succ_le hi)
      have hs := hstep i hprev.1 hprev.2 (Nat.find_min hEnd (Nat.lt_of_succ_le hi))
      exact ⟨hs.1,hs.2.1⟩
  refine ⟨n,c,hc0,(hInv n le_rfl).1.2,?_,fun i hi=>(hL i (hInv i hi).2).1,Nat.find_spec hEnd⟩
  intro i hi
  have hprev := hInv i hi.le
  exact (hstep i hprev.1 hprev.2 (Nat.find_min hEnd hi)).2.2.1

/-- A chain covering a later deterministic horizon covers any earlier
horizon by ending at the last completed loop. -/
theorem truncate_chain {a : PlaneRay} {s T U : ℝ} (hsT : s≤T) (hTU : T≤U)
    (Rule : ℝ→Prop) (Next : ℝ→ℝ→Prop)
    (hRead : ∀ x t,Next x t→InjOn a.η (Ico x t))
    (h : ∃ n : ℕ,∃ c : ℕ→ℝ,c 0=s ∧ c n≤U ∧
      (∀ i<n,Next (c i) (c (i+1))) ∧ (∀ i≤n,Rule (c i)) ∧
        InjOn a.η (Icc (c n) U)) :
    ∃ n : ℕ,∃ c : ℕ→ℝ,c 0=s ∧ c n≤T ∧
      (∀ i<n,Next (c i) (c (i+1))) ∧ (∀ i≤n,Rule (c i)) ∧
        InjOn a.η (Icc (c n) T) := by
  obtain ⟨n,c,h0,hn,hStep,hRule,hI⟩ := h
  by_cases ht : c n≤T
  · exact ⟨n,c,h0,ht,hStep,hRule,hI.mono (Icc_subset_Icc le_rfl hTU)⟩
  · have hex : ∃ i,T<c i := ⟨n,lt_of_not_ge ht⟩
    let i := Nat.find hex
    have hi : T<c i := Nat.find_spec hex
    have hin : i≤n := Nat.find_min' hex (lt_of_not_ge ht)
    have hi0 : i≠0 := by
      intro hz
      rw [hz,h0] at hi
      exact hi.not_ge hsT
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hm' : m<i := by omega
    have hmT : c m≤T := le_of_not_gt (Nat.find_min hex hm')
    have hmn : m<n := hm'.trans_le hin
    have hnext := hRead (c m) (c (m+1)) (hStep m hmn)
    refine ⟨m,c,h0,hmT,fun j hj=>hStep j (hj.trans hmn),
      fun j hj=>hRule j (hj.trans hmn.le),hnext.mono ?_⟩
    intro x hx
    exact ⟨hx.1,hx.2.trans_lt (by simpa [hm] using hi)⟩

/-- Countably many deterministic caps give a single event for all
future horizons. -/
theorem covers_all_caps {p : Seed} (hp : p.good) (hq : p.q<4)
    (Closes Rule : PlaneRay→ℝ→Prop) (Next : PlaneRay→ℝ→ℝ→Prop)
    (hlocal : ∀ τ,RecordStop p.rayLaw PlaneRay.past τ →
      ∀ᵐ a∂p.rayLaw,Closes a (τ a)→Rule a (τ a) ∧
        ((∃ t,∃ u∈Ico (τ a) t,a.η u=a.η t)→∃ t,Next a (τ a) t))
    (hRead : ∀ a x t,Next a x t→InjOn a.η (Ico x t) ∧
      (∃ u∈Ioo x t,a.η u=a.η t) ∧ Closes a t)
    (τ : PlaneRay→ℝ) (hτ : RecordStop p.rayLaw PlaneRay.past τ) :
    ∀ᵐ a∂p.rayLaw,Closes a (τ a)→∀ T>τ a,
      ∃ n : ℕ,∃ c : ℕ→ℝ,c 0=τ a ∧ c n≤T ∧
        (∀ i<n,Next a (c i) (c (i+1))) ∧
        (∀ i≤n,Rule a (c i)) ∧ InjOn a.η (Icc (c n) T) := by
  have h := ae_all_iff.2 fun N : ℕ=>covers_at_cap hp hq Closes Rule Next hlocal hRead τ hτ N
  filter_upwards [h] with a ha hC T hT
  obtain ⟨N,hN⟩ := exists_nat_gt T
  exact truncate_chain hT.le hN.le (Rule a) (Next a) (fun x t ht=>(hRead a x t ht).1)
    (ha N hC (hT.le.trans hN.le))

end IGBlueprint.Lib.N28_1CoverCap

#print axioms IGBlueprint.Lib.N28_1CoverCap.covers_at_cap
#print axioms IGBlueprint.Lib.N28_1CoverCap.truncate_chain
#print axioms IGBlueprint.Lib.N28_1CoverCap.covers_all_caps
