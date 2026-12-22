import IGBlueprint.Lib.N28_1FinReach
import IGBlueprint.Lib.N28_1FinClean

/-! Clean closings occur in disjoint time windows with a conditional
probability bounded from below, hence at arbitrarily early and late times. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1Fin

variable {a : PlaneRay}

theorem sucTest_le {q t : ℝ} {y : Traj} (h : y ∈ sucTest q t) : q ≤ t := by
  by_contra! hlt
  obtain ⟨k,hk⟩ := h.1
  obtain ⟨u,v,h1,-⟩ := hk 0
  have hc (x : ℝ) : clamp q t x = q := by
    unfold clamp
    exact max_eq_left ((min_le_left _ _).trans hlt.le)
  rw [hc,hc,sub_self] at h1
  have : (0 : ℝ) < 1/((k : ℝ)+1) := by positivity
  linarith

theorem suc_of_loopEv (h : GoodPlane a) {s L : ℝ} (hm : inn a s ∈ loopEv L) :
    ∃ u : ℚ, 0 ≤ u ∧ Suc a.η a.X (s+u) (s+L) := by
  obtain ⟨⟨u,hu⟩,hr⟩ := hm
  have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu
  have huL := sucTest_le hr
  have hgap (t : ℝ≥0) : (inn a s).oneGap t = 2*π-a.X (s+t) := inn_V a s t
  have hG : Continuous (inn a s).oneGap := by
    have he : (inn a s).oneGap = fun t : ℝ≥0 => 2*π-a.X (s+t) := funext hgap
    rw [he]
    exact continuous_const.sub (h.passive s).1
  obtain ⟨T,hT,⟨v,hv,he⟩,hno⟩ := (rtrj_mem_sucTest' (r := inn a s) (inward_allGen h.gen s) hG
    (inward_coverTip_injective h s) hu' huL).1 hr
  have htip (x : ℝ) (hx : 0 ≤ x) : a.inv s (pt (radialTip (a.inward s).W x.toNNReal)) = pt (a.η (s+x)) := by
    have h1 := (step_at h.gen s x.toNNReal).2.1
    rwa [Real.coe_toNNReal _ hx] at h1
  refine ⟨u,hu,s+T,⟨by linarith [hT.1],by linarith [hT.2]⟩,⟨s+v,⟨by linarith [hv.1],by linarith [hv.2]⟩,?_⟩,fun x hx => ?_⟩
  · have he' : radialTip (a.inward s).W v.toNNReal = radialTip (a.inward s).W T.toNNReal := he
    have h1 := htip v (hu'.trans hv.1)
    rw [he',htip T (hu'.trans hT.1.le)] at h1
    exact (OnePoint.coe_injective h1).symm
  · have hx0 : 0 ≤ x-s := by linarith [hx.1]
    have h1 := hno (x-s) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    simp only [hgap] at h1
    rw [Real.coe_toNNReal _ hx0,add_sub_cancel] at h1
    intro hh
    rcases hh with hh | hh
    · exact h1 (Or.inr (by linarith))
    · exact h1 (Or.inl (by linarith))

/-- **One trial.** Given the past of `s`, no loop closes in the next window
with probability at most `1-p`. -/
theorem trial_le {p₀ : Seed} (hp : p₀.good) {L : ℝ} {p : ℝ≥0∞}
    (hL : ∀ w x, x ∈ Icc (0 : ℝ) (2*π) → p ≤ OneRadial p₀.q p₀.ρ (-p₀.μ) w x (loopEv L)) (s : ℝ)
    {B : Set PlaneRay} (hB : Known p₀.rayLaw (observed fun a : PlaneRay => a.past s) B) :
    p₀.rayLaw (B ∩ {a | inn a s ∉ loopEv L}) ≤ (1-p)*p₀.rayLaw B := by
  have hP := N24_5.planeLaw_rayLaw hp
  obtain ⟨_,⟨C,hC,rfl⟩,hBC⟩ := hB
  have hgen := hP.2.1
  obtain ⟨-,-,-,-,-,-,hK⟩ := hP.2.2 s
  have hm := N20_1R.measurable_Sh (2*π)
  let B' : Set Radial := N20_1R.Sh (2*π) ⁻¹' (loopEv L)ᶜ
  have hB'm : MeasurableSet B' := hm (measurableSet_loopEv L).compl
  let A : Set (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) := (fun z => z.2.1) ⁻¹' C
  have hA : MeasurableSet A := (measurable_fst.comp measurable_snd) hC
  have h1 := hK A B' hA hB'm
  have h2 : p₀.rayLaw (B ∩ {a | inn a s ∉ loopEv L}) =
      p₀.rayLaw {a | a.record p₀.ρ s ∈ A ∧ a.inward s ∈ B'} := by
    refine measure_congr (hBC.mono fun a ha => propext ?_)
    exact and_congr_left fun _ => ha
  have h3 : p₀.rayLaw B = p₀.rayLaw ((fun a : PlaneRay => a.record p₀.ρ s) ⁻¹' A) :=
    measure_congr (hBC.mono fun a ha => propext ha)
  rw [h2,h1,h3,←setLIntegral_const]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [hgen] with a ha
  obtain ⟨-,-,-,hs⟩ := ha.1 s
  have hX := (hs s le_rfl).1
  have hx : a.v s+2*π-a.w s ∈ Icc 0 (2*π) := by
    unfold PlaneRay.v
    unfold fullTurn at hX
    constructor <;> linarith [hX.1,hX.2]
  have := N20_1G.prob (q := p₀.q) (μ := -p₀.μ) (w := a.w s) hp.2 hx
  calc radial p₀.q (-p₀.μ) (CircleWord.reciprocal (a.w s) (a.v s) p₀.ρ) B'
    _ = ((radial p₀.q (-p₀.μ) (CircleWord.reciprocal (a.w s) (a.v s) p₀.ρ)).map (N20_1R.Sh (2*π))) (loopEv L)ᶜ :=
      (Measure.map_apply hm (measurableSet_loopEv L).compl).symm
    _ = OneRadial p₀.q p₀.ρ (-p₀.μ) (a.w s) (a.v s+2*π-a.w s) (loopEv L)ᶜ := by
      rw [radial_reciprocal_map hp.2 hx]
    _ = 1-OneRadial p₀.q p₀.ρ (-p₀.μ) (a.w s) (a.v s+2*π-a.w s) (loopEv L) := prob_compl_eq_one_sub (measurableSet_loopEv L)
    _ ≤ 1-p := tsub_le_tsub_left (hL _ _ hx) _

/-- No clean closing by `t`, seen from after `m`. -/
def noClean (m t : ℝ) : Set PlaneRay := {a | ∀ u : ℚ, m ≤ u → ¬ Suc a.η a.X u t}

theorem known_noClean {p : Seed} (hp : p.good) (hq : p.q < 4) (m t : ℝ) :
    Known p.rayLaw (observed fun a : PlaneRay => a.past t) (noClean m t) := by
  have he : noClean m t = ⋂ u : {u : ℚ // m ≤ u}, {a : PlaneRay | Suc a.η a.X (u : ℚ) t}ᶜ := by
    ext a
    simp only [noClean,mem_ofPred_eq,mem_iInter,Subtype.forall,mem_compl_iff]
  rw [he]
  refine known_iInter fun u => ?_
  obtain ⟨B,hB,h⟩ := known_suc hp hq (u : ℚ) t
  exact ⟨Bᶜ,hB.compl,h.mono fun a ha => not_congr ha⟩

theorem noClean_le {p : Seed} (hp : p.good) (hq : p.q < 4) {L : ℕ} {p₁ : ℝ≥0∞}
    (hL : ∀ w x, x ∈ Icc (0 : ℝ) (2*π) → p₁ ≤ OneRadial p.q p.ρ (-p.μ) w x (loopEv L)) (m : ℤ) (n : ℕ) :
    p.rayLaw (noClean m (m+n*L)) ≤ (1-p₁)^n := by
  have := (N24_5.planeLaw_rayLaw hp).1
  induction n with
  | zero =>
    rw [pow_zero]
    exact prob_le_one
  | succ n ih =>
    have h1 := trial_le hp hL ((m : ℝ)+n*L) (known_noClean hp hq m (m+n*L))
    have h2 : p.rayLaw (noClean m (m+(n+1 : ℕ)*L)) ≤
        p.rayLaw (noClean m (m+n*L) ∩ {a | inn a ((m : ℝ)+n*L) ∉ loopEv L}) := by
      refine measure_mono_ae ?_
      filter_upwards [ae_goodPlane hp hq] with a h ha
      have hle : (m : ℝ)+n*L+L = m+(n+1 : ℕ)*L := by push_cast; ring
      refine ⟨fun u hu hs => ha u hu (hs.mono ?_),fun hh => ?_⟩
      · rw [←hle]
        linarith [(L.cast_nonneg : (0 : ℝ) ≤ L)]
      · obtain ⟨u,hu,hs⟩ := suc_of_loopEv h hh
        have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu
        have hnL : (0 : ℝ) ≤ n*L := by positivity
        refine ha ((m : ℚ)+n*L+u) (by push_cast; linarith) ?_
        rw [←hle]
        push_cast
        exact hs
    calc p.rayLaw (noClean m (m+(n+1 : ℕ)*L)) ≤ (1-p₁)*p.rayLaw (noClean m (m+n*L)) := h2.trans h1
      _ ≤ (1-p₁)*(1-p₁)^n := by gcongr
      _ = (1-p₁)^(n+1) := (pow_succ' _ _).symm

/-- **Clean closings exist** after every integer and before every integer. -/
theorem ae_exists_clean {p : Seed} (hp : p.good) (hq : p.q < 4) (hc : p.ρ < avoid p.q) :
    ∀ᵐ a ∂p.rayLaw, (∀ k : ℕ, (cleanBy (-(k : ℝ)) a).Nonempty) ∧
      ∀ M : ℕ, ∃ u : ℚ, Suc a.η a.X u (-(M : ℝ)) := by
  obtain ⟨L,p₁,hp₁,hL⟩ := exists_loop (μ := -p.μ) ⟨hp.1,hq⟩ hp.2 hc
  have hlim : Tendsto (fun n : ℕ => (1-p₁)^n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp₁.ne')
  have hnull {S : Set PlaneRay} (h : ∀ n : ℕ, p.rayLaw S ≤ (1-p₁)^n) : ∀ᵐ a ∂p.rayLaw, a ∉ S :=
    measure_eq_zero_iff_ae_notMem.1 (le_antisymm (ge_of_tendsto' hlim h) bot_le)
  have h1 : ∀ᵐ a ∂p.rayLaw, ∀ k : ℕ, a ∉ {a : PlaneRay | ¬ (cleanBy (-(k : ℝ)) a).Nonempty} := by
    refine ae_all_iff.2 fun k => hnull fun n => ?_
    refine le_trans (measure_mono ?_) (noClean_le hp hq hL (-(k : ℤ)) n)
    intro a ha u hu hs
    push_cast at hu
    exact ha ⟨_,u,hu,hs⟩
  have h2 : ∀ᵐ a ∂p.rayLaw, ∀ M : ℕ, a ∉ {a : PlaneRay | ¬ ∃ u : ℚ, Suc a.η a.X u (-(M : ℝ))} := by
    refine ae_all_iff.2 fun M => hnull fun n => ?_
    refine le_trans (measure_mono ?_) (noClean_le hp hq hL (-(M : ℤ)-n*L) n)
    intro a ha u _ hs
    push_cast at hs
    rw [sub_add_cancel] at hs
    exact ha ⟨u,hs⟩
  filter_upwards [h1,h2] with a h1 h2
  exact ⟨fun k => not_not.1 (h1 k),fun M => not_not.1 (h2 M)⟩

end IGBlueprint.Lib.N28_1Fin
