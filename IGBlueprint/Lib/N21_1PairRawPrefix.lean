import IGBlueprint.Lib.N21_1PairRandomRestart
import IGBlueprint.Lib.N21_1PairAppend

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Exact radial evolution on a closed finite interval during which all
cut states are live. -/
def RawPrefix (q μ : ℝ) (a : CircleWord) (B : Angle) (z : RawState a)
    (X : Radial) (T : ℝ≥0) : Prop :=
  ∀ t≤T, (X.atCut a t).ordered ∧ ¬(X.atCut a t).killed ∧
    (∀ i : a.Idx, noCollisionTime (X.gap a i) t ∧ X.V i.val t=z.2 i+cotInt (X.gap a i) t) ∧
    X.W t=z.1+Real.sqrt q*B t+q*μ*t-(∑ i : a.Idx,a.ρ i*cotInt (X.gap a i) t)/2

theorem RawWindow.prefix {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {X : Radial} {T : ℝ≥0} (h : RawWindow q μ a B z X T) :
    RawPrefix q μ a B z X T := h.2.2

def radialRawState (a : CircleWord) (X : Radial) (t : ℝ≥0) : RawState a :=
  (X.W t, fun i => X.V i.val t)

@[simp] theorem radialRawState_gap (a : CircleWord) (X : Radial) (i : a.Idx) (t : ℝ≥0) :
    rawStateGap a (radialRawState a X t) i=X.gap a i t := rfl

theorem rawStateWord_radialRawState (a : CircleWord) (X : Radial) (t : ℝ≥0) :
    rawStateWord a (radialRawState a X t)=X.atCut a t := by
  unfold rawStateWord Radial.atCut
  change CircleWord.mk (X.W t) (List.ofFn fun i : a.Idx => ((rawStatePath a (radialRawState a X t)).V i.val 0,a.ρ i,a.turns i))=_
  apply congrArg (CircleWord.mk (X.W t))
  apply congrArg List.ofFn
  funext i
  simp [rawStatePath,radialRawState]

theorem RawPrefix.initial {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {X : Radial} {T : ℝ≥0} (h : RawPrefix q μ a B z X T) (hB : B 0=0) :
    radialRawState a X 0=z := by
  obtain ⟨_,_,hf,hw⟩ := h 0 bot_le
  have hc (i : a.Idx) : cotInt (X.gap a i) 0=0 := by simp [cotInt]
  apply Prod.ext
  · simpa [radialRawState,hB,hc] using hw
  · funext i
    simpa [radialRawState,hc] using (hf i).2

theorem noCollisionTime_append {X : Angle} {s t : ℝ≥0}
    (h₁ : noCollisionTime X s) (h₂ : noCollisionTime (fun u => X (s+u)) t) :
    noCollisionTime X (s+t) := by
  refine ⟨?_,h₁.2.1.trans (intervalIntegrable_of_shift (f := fun u => (X u)⁻¹) h₂.2.1),
    h₁.2.2.trans (intervalIntegrable_of_shift (f := fun u => (2*π-X u)⁻¹) h₂.2.2)⟩
  have hu : Icc (0:ℝ) ((s+t:ℝ≥0):ℝ)=Icc 0 (s:ℝ) ∪ Icc (s:ℝ) ((s+t:ℝ≥0):ℝ) := by
    symm
    exact Icc_union_Icc_eq_Icc s.2 (NNReal.coe_le_coe.2 le_self_add)
  have hps : ∀ᵐ u ∂volume.restrict (Icc 0 (t:ℝ)), 0 < X (s+u.toNNReal) ∧ 0 < 2*π-X (s+u.toNNReal) :=
    h₂.1.mono fun _ h => ⟨h.1,sub_pos.2 h.2⟩
  rw [hu,ae_restrict_union_iff]
  exact ⟨h₁.1,(ae_pos_of_shift (X := X) (Y := fun v => 2*π-X v) hps).mono fun _ h => ⟨h.1,sub_pos.1 h.2⟩⟩

/-- A path obeying the radial equations separately before and after a
finite cut obeys the exact equations on their union. -/
theorem rawPrefix_append {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {X : Radial} {s t : ℝ≥0} (hX : X.frozen a)
    (h₁ : RawPrefix q μ a B z X s)
    (h₂ : RawPrefix q μ a (fun u => B (s+u)-B s) (radialRawState a X s)
      (X.rest s) t) :
    RawPrefix q μ a B z X (s+t) := by
  intro u hu
  by_cases hs : u ≤ s
  · exact h₁ u hs
  · have hsu := le_of_not_ge hs
    have htu : u-s ≤ t := tsub_le_iff_right.2 (by simpa only [add_comm] using hu)
    have he := add_tsub_cancel_of_le hsu
    obtain ⟨ho,hK,hf,hw⟩ := h₂ (u-s) htu
    obtain ⟨_,_,hf₀,hw₀⟩ := h₁ s le_rfl
    have hcut : (X.rest s).atCut a (u-s)=X.atCut a u := by
      simp only [Radial.atCut,Radial.rest,he]
    rw [hcut] at ho hK
    have hshift (i : a.Idx) : (X.rest s).gap a i=fun v => X.gap a i (s+v) := rfl
    have hn (i : a.Idx) : noCollisionTime (X.gap a i) u := by
      have hh := noCollisionTime_append (hf₀ i).1 (hshift i ▸ (hf i).1)
      rwa [he] at hh
    have hi (i : a.Idx) : cotInt (X.gap a i) u=cotInt (X.gap a i) s+
        cotInt ((X.rest s).gap a i) (u-s) := by
      have hI := GapContraction.intervalIntegrable_cot
        (((hX.2.1 i.val).add continuous_const).sub hX.1) (hn i)
      change IntervalIntegrable (fun r : ℝ => Real.cot (X.gap a i r.toNNReal/2)) volume 0 (u:ℝ) at hI
      have hh : IntervalIntegrable (fun r : ℝ => Real.cot (X.gap a i r.toNNReal/2)) volume 0 (s+(u-s):ℝ≥0) := by
        simpa only [he] using hI
      have h := integral_split_shift (f := fun v => Real.cot (X.gap a i v/2)) hh
      simpa only [he,cotInt,hshift] using h
    refine ⟨ho,hK,fun i => ⟨hn i,?_⟩,?_⟩
    · have hh := (hf i).2
      change X.V i.val (s+(u-s))=X.V i.val s+cotInt ((X.rest s).gap a i) (u-s) at hh
      rw [he,(hf₀ i).2] at hh
      linarith [hi i]
    · change X.W (s+(u-s))=X.W s+Real.sqrt q*(B (s+(u-s))-B s)+q*μ*(u-s:ℝ≥0)-
        (∑ i : a.Idx,a.ρ i*cotInt ((X.rest s).gap a i) (u-s))/2 at hw
      have hsum : (∑ i : a.Idx,a.ρ i*cotInt (X.gap a i) u)=
          (∑ i : a.Idx,a.ρ i*cotInt (X.gap a i) s)+
          ∑ i : a.Idx,a.ρ i*cotInt ((X.rest s).gap a i) (u-s) := by
        simp only [hi,mul_add,Finset.sum_add_distrib]
      rw [he,hw₀,NNReal.coe_sub hsu] at hw
      rw [hsum]
      linarith

end IGBlueprint.Lib.N21_1Pair
