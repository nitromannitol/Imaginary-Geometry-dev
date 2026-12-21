import IGBlueprint.Lib.N28_1BankRestrict
import IGBlueprint.Lib.N23_1AccessAtCut
import IGBlueprint.Lib.N23_1JordanSpine

/-! Q011 B. Exact invariant for the unvisited original bank at
separated cuts. The force-to-upper-access open interval parametrizes
the remaining original circle, while all other accesses read the
actual traced set. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1BankState

open N23_1

def hits (W : Angle) (s : ℝ≥0) : Set ℝ≥0 := {t∈Ioc 0 s | radialTip W t∈circle}

def BankState (W g : Angle) (s : ℝ≥0) : Prop :=
  ∃ l b : ℝ,∃ x : ℝ→ℝ,∃ c : ℝ≥0→ℝ,
    l∈Ico 0 (2*Real.pi) ∧ b∈Ioc (W s+g s) (W s+2*Real.pi) ∧
    StrictMonoOn x (Ioo (W s+g s) b) ∧
    BijOn x (Ioo (W s+g s) b) (Ioo l (2*Real.pi)) ∧
    (∀ θ∈Ioo (W s+g s) b,radialInv W s (cis θ)=cis (W 0+x θ)) ∧
    (∀ θ∈Icc (W s) (W s+2*Real.pi),θ∉Ioo (W s+g s) b→
      radialInv W s (cis θ)∈radialTip W '' Icc 0 s) ∧
    StrictMonoOn c (hits W s) ∧
    ∀ t∈hits W s,c t∈Ioc 0 l ∧ radialTip W t=cis (W 0+c t)

/-- The launch with zero rightward gap has the whole original bank. -/
theorem bank_zero {W g : Angle} (hg : diskGenerated W 0) (hg0 : g 0=0) : BankState W g 0 := by
  let x (θ : ℝ) := θ-W 0
  refine ⟨0,W 0+2*Real.pi,x,fun _=>0,⟨le_rfl,by positivity⟩,
    ⟨by rw [hg0,add_zero];linarith [Real.pi_pos],le_rfl⟩,?_,?_,?_,?_,?_,?_⟩
  · intro u hu v hv he;dsimp [x];linarith
  · rw [hg0,add_zero]
    refine ⟨fun θ hθ=>⟨by dsimp [x];linarith [hθ.1],by dsimp [x];linarith [hθ.2]⟩,
      fun u hu v hv h=>by dsimp [x] at h;linarith,fun v hv=>?_⟩
    exact ⟨W 0+v,⟨by linarith [hv.1],by linarith [hv.2]⟩,by dsimp [x];ring⟩
  · intro θ hθ
    rw [N20_2.radialInv_time_zero hg (RadSew.mem_closure_D_cis _)]
    congr 1;dsimp [x];ring
  · intro θ hθ hnot
    rw [hg0,add_zero] at hnot
    have he : θ=W 0 ∨ θ=W 0+2*Real.pi := by
      by_contra! hn
      exact hnot ⟨lt_of_le_of_ne hθ.1 (Ne.symm hn.1),lt_of_le_of_ne hθ.2 hn.2⟩
    refine ⟨0,⟨le_rfl,le_rfl⟩,?_⟩
    rw [radialTip_at_zero hg,N20_2.radialInv_time_zero hg (RadSew.mem_closure_D_cis _)]
    rcases he with h|h
    · rw [h]
    · rw [h,N74_1Full.cis_add_two_pi]
  · intro u hu v hv huv
    exact (hu.1.1.not_ge hu.1.2).elim
  · intro u hu
    exact (hu.1.1.not_ge hu.1.2).elim

/-- The strictly unvisited arc in the invariant misses the full trace. -/
theorem bank_arc_avoids {W g : Angle} {s : ℝ≥0} {l : ℝ} {c : ℝ≥0→ℝ}
    (hl : l∈Ico 0 (2*Real.pi)) (h0 : radialTip W 0=cis (W 0))
    (hC : ∀ t∈hits W s,c t∈Ioc 0 l ∧ radialTip W t=cis (W 0+c t))
    {v : ℝ} (hv : v∈Ioo l (2*Real.pi)) : cis (W 0+v)∉radialTip W '' Icc 0 s := by
  rintro ⟨t,ht,he⟩
  rcases eq_or_lt_of_le ht.1 with h|h
  · rw [←h,h0] at he
    have hread := cis_eq_of_single_turn (show W 0≤W 0+v by linarith [hl.1,hv.1])
      (by linarith [hv.2]) he
    rcases hread with hread|hread <;> linarith [hl.1,hv.1,hv.2]
  · have hhit : t∈hits W s := ⟨⟨h,ht.2⟩,he.symm ▸ SectorSeparation.cis_mem_circle _⟩
    obtain ⟨hc,hread⟩ := hC t hhit
    rw [hread] at he
    have hread := cis_eq_of_single_turn (show W 0+c t≤W 0+v by linarith [hc.2,hv.1])
      (by linarith [hc.1,hv.2]) he
    rcases hread with hread|hread <;> linarith [hc.1,hc.2,hv.1,hv.2]

/-- At a cut satisfying the bank invariant, every angle in the final
short unforced interval is accessible and the original circle visits
have the required ordered coordinates. -/
theorem retained_of_bank {W g : Angle} {s : ℝ≥0} (hg : diskGenerated W s)
    (hg0 : diskGenerated W 0) (h : BankState W g s) :
    ∃ ε∈Ioo (0:ℝ) (2*Real.pi),
      (∀ v∈Ioo 0 ε,cis (W 0-v)∈closure (radialDomain W s) ∧
        cis (W 0-v)∉radialTip W '' Icc 0 s) ∧
      ∃ c : ℝ≥0→ℝ,StrictMonoOn c (hits W s) ∧
        ∀ t∈hits W s,c t∈Ioo 0 (2*Real.pi-ε) ∧ radialTip W t=cis (W 0+c t) := by
  obtain ⟨l,b,x,c,hl,hb,hmono,hbij,hread,hrest,hcm,hC⟩ := h
  let ε := (2*Real.pi-l)/2
  have hε : ε∈Ioo 0 (2*Real.pi) := ⟨by dsimp [ε];linarith [hl.2],by dsimp [ε];linarith [hl.1,Real.pi_pos]⟩
  refine ⟨ε,hε,?_,c,hcm,?_⟩
  · intro v hv
    let u := 2*Real.pi-v
    have hu : u∈Ioo l (2*Real.pi) := ⟨by dsimp [u,ε] at *;linarith [hl.2,hv.2],by dsimp [u];linarith [hv.1]⟩
    obtain ⟨θ,hθ,hxθ⟩ := hbij.surjOn hu
    have hEq : cis (W 0+u)=cis (W 0-v) := by
      rw [show W 0+u=W 0-v+2*Real.pi by dsimp [u];ring,N74_1Full.cis_add_two_pi]
    rw [←hEq]
    refine ⟨?_,bank_arc_avoids (g:=g) hl (radialTip_at_zero hg0) hC hu⟩
    have hcl := hg.1.image_closure (mem_image_of_mem (radialInv W s) (RadSew.mem_closure_D_cis θ))
    rw [hg.2.2.1.image_eq,hread θ hθ,hxθ] at hcl
    exact hcl
  · intro t ht
    obtain ⟨hct,hread⟩ := hC t ht
    exact ⟨⟨hct.1,by dsimp [ε];linarith [hct.2,hl.2]⟩,hread⟩

end IGBlueprint.Lib.N28_1BankState

#print axioms IGBlueprint.Lib.N28_1BankState.hits
#print axioms IGBlueprint.Lib.N28_1BankState.BankState
#print axioms IGBlueprint.Lib.N28_1BankState.bank_zero
#print axioms IGBlueprint.Lib.N28_1BankState.bank_arc_avoids
#print axioms IGBlueprint.Lib.N28_1BankState.retained_of_bank
