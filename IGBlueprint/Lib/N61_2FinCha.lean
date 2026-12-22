import IGBlueprint.Lib.N61_2FinAng
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N47_2FinEdgReg

/-!
# Node 61.2, `ChartStep` and `MoveStep`: the last chart in terms of angles
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen)

/-- The angle seen from the pole as a coordinate of the line. -/
structure Par (F : SphereMap) (w₀ g : ℝ) (φ : ℝ → ℝ) : Prop where
  inj : InjOn F (closure half)
  img : F '' closure half = closure disc
  cts : ContinuousOn F (closure half)
  gap : g ∈ Ioo 0 fullTurn
  eq : ∀ x ≠ 0, F (realPt x) = cpt (w₀ + φ x)
  pos : ∀ x > 0, φ x ∈ Ioo 0 g
  neg : ∀ x < 0, φ x ∈ Ioo g fullTurn
  mpos : StrictMonoOn φ (Ioi 0)
  mneg : StrictMonoOn φ (Iio 0)
  spos : ∀ ψ ∈ Ioo 0 g, ∃ x > 0, φ x = ψ
  sneg : ∀ ψ ∈ Ioo g fullTurn, ∃ x < 0, φ x = ψ

/-- **Every chart of the disc.** -/
theorem exists_par {F : SphereMap} {w₀ g : ℝ} (hg : g ∈ Ioo 0 fullTurn) (hF : StripChart F disc (cpt w₀) (cpt (w₀ + g))) :
    ∃ φ, Par F w₀ g φ := by
  have hpi := Real.pi_pos
  unfold fullTurn at hg
  set u : ℂ := cis (π - g / 2) with hu
  have hga : π - g / 2 ∈ Ioo 0 π := ⟨by linarith [hg.2], by linarith [hg.1]⟩
  have huH : u ∈ H := by
    show 0 < u.im
    have : u.im = Real.sin (π - g / 2) := by rw [hu]; unfold cis; rw [Complex.exp_ofReal_mul_I_im]
    rw [this]; exact Real.sin_pos_of_pos_of_lt_pi hga.1 hga.2
  have harg : 2 * u.arg = 2 * π - g := by
    rw [hu, show cis (π - g / 2) = Complex.cos ((π - g / 2 : ℝ) : ℂ) + Complex.sin ((π - g / 2 : ℝ) : ℂ) * Complex.I from Complex.exp_mul_I _,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [hga.1], hga.2.le⟩]
    ring
  have h1 := strip_std huH w₀
  have e : cpt (w₀ - 2 * u.arg) = cpt (w₀ + g) := by
    rw [← cpt_two_pi]; congr 1; rw [harg]; unfold fullTurn; ring
  rw [e] at h1
  obtain ⟨a, ha, hEq⟩ := N17_2Chart.stripChart_unique pole_disc hF h1
  have hre : ∀ x : ℝ, F (realPt x) = cpt (w₀ + (ang u (a * x) - 2 * u.arg)) := fun x => by
    rw [hEq (N9_8.realPt_mem_closure_half x)]
    show std w₀ u (dilation a (realPt x)) = _
    rw [show dilation a (realPt x) = realPt (a * x) by show pt ((a : ℂ) * (x : ℂ)) = pt ((a * x : ℝ) : ℂ); push_cast; rfl, std_real huH]
  have hm := ang_mono huH
  have h0 : ang u 0 = 2 * u.arg := ang_zero
  have himg : F '' closure half = closure disc := by
    have h5 : IsClosed (F '' closure half) := (N47_2Fin.compact_chalf.image_of_continuousOn hF.1.1.2).isClosed
    refine Subset.antisymm ?_ (h5.closure_subset_iff.2 ?_)
    · rw [← hF.1.1.1.2.2.1.image_eq]; exact hF.1.1.2.image_closure
    · rw [← hF.1.1.1.2.2.1.image_eq]; exact image_mono subset_closure
  refine ⟨fun x => if 0 < x then ang u (a * x) - 2 * u.arg else ang u (a * x) - 2 * u.arg + 2 * π, hF.2, himg, hF.1.1.2, hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hre]
    by_cases h : 0 < x
    · simp only [h, ite_true]
    · simp only [h, ite_false]
      rw [← cpt_two_pi (w₀ + _)]; congr 1; unfold fullTurn; ring
  · intro x hx
    have h2 := hm (mul_pos ha hx)
    have h3 := ang_mem huH (a * x)
    simp only [hx, ite_true]
    rw [h0] at h2
    constructor <;> linarith [h3.2]
  · intro x hx
    have h2 := hm (mul_neg_of_pos_of_neg ha hx)
    have h3 := ang_mem huH (a * x)
    simp only [not_lt.2 hx.le, ite_false]
    rw [h0] at h2
    unfold fullTurn
    constructor <;> linarith [h3.1]
  · intro x hx y hy hxy
    simp only [show 0 < x from hx, show 0 < y from hy, ite_true]
    linarith [hm (mul_lt_mul_of_pos_left hxy ha)]
  · intro x hx y hy hxy
    simp only [not_lt.2 (mem_Iio.1 hx).le, not_lt.2 (mem_Iio.1 hy).le, ite_false]
    linarith [hm (mul_lt_mul_of_pos_left hxy ha)]
  · intro ψ hψ
    have h2 : ψ + 2 * u.arg ∈ Ioo 0 (2 * π) := by rw [harg]; constructor <;> linarith [hψ.1, hψ.2, hg.2]
    have h3 : 0 < pos u (ψ + 2 * u.arg) := by
      by_contra h
      have := hm.monotone (not_lt.1 h)
      rw [ang_pos huH h2, h0] at this; linarith [hψ.1]
    refine ⟨pos u (ψ + 2 * u.arg) / a, div_pos h3 ha, ?_⟩
    simp only [div_pos h3 ha, ite_true]
    rw [mul_div_cancel₀ _ ha.ne', ang_pos huH h2]; ring
  · intro ψ hψ
    unfold fullTurn at hψ
    have h2 : ψ + 2 * u.arg - 2 * π ∈ Ioo 0 (2 * π) := by rw [harg]; constructor <;> linarith [hψ.1, hψ.2, hg.1]
    have h3 : pos u (ψ + 2 * u.arg - 2 * π) < 0 := by
      by_contra h
      have := hm.monotone (not_lt.1 h)
      rw [ang_pos huH h2, h0] at this; linarith [hψ.2]
    refine ⟨pos u (ψ + 2 * u.arg - 2 * π) / a, div_neg_of_neg_of_pos h3 ha, ?_⟩
    simp only [not_lt.2 (div_neg_of_neg_of_pos h3 ha).le, ite_false]
    rw [mul_div_cancel₀ _ ha.ne', ang_pos huH h2]; ring

/-- An injective chart keeps the earlier part. -/
theorem image_Ico {c d : Curve} {Φ : SphereMap} {σ : ℝ → ℝ} (h : Seen c d Φ σ) : d.run '' Ico 0 1 = Φ '' (c.run '' Ico 0 1) := by
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := h.surj ⟨hy.1, hy.2.le⟩
    exact ⟨_, ⟨x, ⟨hx.1, lt_of_le_of_ne hx.2 fun e => by have := hy.2; rw [e, h.one] at this; exact lt_irrefl _ this⟩, rfl⟩, (h.run x hx).symm⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' : x ∈ unitInterval := ⟨hx.1, hx.2.le⟩
    exact ⟨σ x, ⟨(h.mem hx').1, by rw [← h.one]; exact h.mono hx' h1 hx.2⟩, h.run x hx'⟩

/-- Two angles in one turn with the same point are equal. -/
theorem ang_inj {w₀ a b : ℝ} (ha : a ∈ Ico 0 fullTurn) (hb : b ∈ Ico 0 fullTurn) (h : cpt (w₀ + a) = cpt (w₀ + b)) : a = b := by
  have h1 : cis (w₀ + a) = cis (w₀ + b) := OnePoint.coe_injective h
  unfold cis at h1
  rw [Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨n, hn⟩ := h1
  have h2 : ((w₀ + a : ℝ) : ℂ) = ((w₀ + b + n * (2 * π) : ℝ) : ℂ) := by
    have : ((w₀ + a : ℝ) : ℂ) * Complex.I = ((w₀ + b + n * (2 * π) : ℝ) : ℂ) * Complex.I := by rw [hn]; push_cast; ring
    exact mul_right_cancel₀ Complex.I_ne_zero this
  have h3 : a = b + n * (2 * π) := by have := Complex.ofReal_injective h2; linarith
  unfold fullTurn at ha hb
  have hpi := Real.pi_pos
  have h4 : (n : ℝ) < 1 := by
    by_contra h; nlinarith [ha.2, hb.1, not_lt.1 h]
  have h5 : (-1 : ℝ) < n := by
    by_contra h; nlinarith [ha.1, hb.2, not_lt.1 h]
  have h6 : n = 0 := by
    have a1 : n < 1 := by exact_mod_cast h4
    have a2 : -1 < n := by exact_mod_cast h5
    omega
  rw [h3, h6]; simp

section Over
variable {F : SphereMap} {w₀ g : ℝ} {φ : ℝ → ℝ} {A : Curve} {M : Set Sph}

theorem Par.left (h : Par F w₀ g φ) {x : Sph} (hx : x ∈ closure half) : InverseOn F (closure half) (F x) = x :=
  N6_4Fin.inverseOn_eq h.inj hx

theorem Par.seen (h : Par F w₀ g φ) (hA : A.trace ⊆ closure disc) : ∃ σ, Seen A (A.map (InverseOn F (closure half))) (InverseOn F (closure half)) σ := by
  rw [← h.img] at hA
  refine exists_seen ((N14_1.continuousOn_inverseOn N47_2Fin.compact_chalf h.cts h.inj).mono hA) fun x hx y hy e => ?_
  obtain ⟨x', hx', rfl⟩ := hA hx
  obtain ⟨y', hy', rfl⟩ := hA hy
  rw [h.left hx', h.left hy'] at e
  rw [e]

/-- **A jump in a chart, in terms of angles.** -/
theorem Par.over_iff (h : Par F w₀ g φ) (hA : A.trace ⊆ closure disc) :
    (∃ s x, (A.map (InverseOn F (closure half))).skips s 1 x ∧ ∀ z ∈ M, ∃ y : ℝ, F (realPt y) = z ∧ y ∈ s.ray ∧ s.sign * y < s.sign * x) ↔
      Over A w₀ g M := by
  obtain ⟨σ, hσ⟩ := h.seen hA
  have hrl := N9_8.realPt_mem_closure_half
  have hfin : ∀ x, (A.map (InverseOn F (closure half))).run 1 = realPt x ↔ A.finish = F (realPt x) := fun x => by
    rw [show (A.map (InverseOn F (closure half))).run 1 = InverseOn F (closure half) A.finish from hσ.finish]
    have : A.finish ∈ F '' closure half := h.img ▸ hA (N47_2Fin.run_mem A ⟨zero_le_one, le_rfl⟩)
    obtain ⟨x', hx', e⟩ := this
    rw [← e, h.left hx']
    exact ⟨fun e => by rw [e], fun e => h.inj hx' (hrl x) e⟩
  have hvis : ∀ z, realPt z ∈ (A.map (InverseOn F (closure half))).run '' Ico 0 1 ↔ F (realPt z) ∈ A.run '' Ico 0 1 := fun z => by
    rw [image_Ico hσ]
    constructor
    · rintro ⟨y, hy, e⟩
      have : y ∈ F '' closure half := h.img ▸ hA (by obtain ⟨t, ht, rfl⟩ := hy; exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
      obtain ⟨y', hy', rfl⟩ := this
      rw [h.left hy'] at e
      rwa [← e]
    · exact fun hy => ⟨_, hy, h.left (hrl z)⟩
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  constructor
  · rintro ⟨s, x, ⟨-, h2, h3, y, hy, hv⟩, hM⟩
    rw [hfin] at h2
    cases s with
    | right =>
      simp only [Side.sign, Side.ray, one_mul, mem_ofPred_eq] at h3 hy hv hM
      refine ⟨φ x, by rw [h2, h.eq x h3.ne'], Or.inl ⟨h.pos x h3, ⟨φ (max y (x / 2)), ?_, fun ψ hψ hm => ?_⟩, fun z hz => ?_⟩⟩
      · exact h.mpos (show 0 < max y (x / 2) from lt_max_of_lt_right (by linarith)) h3 (max_lt hy (by linarith))
      · obtain ⟨z, hz, rfl⟩ := h.spos ψ hψ
        rw [← h.eq z hz.ne', ← hvis] at hm
        exact h.mpos.monotoneOn hz (show 0 < max y (x / 2) from lt_max_of_lt_right (by linarith)) ((hv z hm).trans (le_max_left _ _))
      · obtain ⟨t, rfl, ht, htx⟩ := hM z hz
        exact ⟨φ t, ⟨(h.pos t ht).1, h.mpos ht h3 htx⟩, h.eq t (ne_of_gt ht)⟩
    | left =>
      simp only [Side.sign, Side.ray, neg_mul, one_mul, mem_ofPred_eq] at h3 hy hv hM
      have h3' : x < 0 := by linarith
      have hneg : -(max y (-x / 2)) < 0 := by
        have : 0 < max y (-x / 2) := lt_max_of_lt_right (by linarith)
        linarith
      refine ⟨φ x, by rw [h2, h.eq x h3'.ne], Or.inr ⟨h.neg x h3', ⟨φ (-(max y (-x / 2))), ?_, fun ψ hψ hm => ?_⟩, fun z hz => ?_⟩⟩
      · refine h.mneg h3' hneg ?_
        have : max y (-x / 2) < -x := max_lt hy (by linarith)
        linarith
      · obtain ⟨z, hz, rfl⟩ := h.sneg ψ hψ
        rw [← h.eq z (ne_of_lt hz), ← hvis] at hm
        refine h.mneg.monotoneOn hneg hz ?_
        have := (hv z hm).trans (le_max_left y (-x / 2))
        linarith
      · obtain ⟨t, rfl, ht, htx⟩ := hM z hz
        have ht' : t < 0 := by linarith
        exact ⟨φ t, ⟨h.mneg h3' ht' (by linarith), (h.neg t ht').2⟩, h.eq t ht'.ne⟩
  · rintro ⟨ψ, hψ, ⟨h2, ⟨η, hη, hv⟩, hM⟩ | ⟨h2, ⟨η, hη, hv⟩, hM⟩⟩
    · obtain ⟨x, hx, rfl⟩ := h.spos ψ h2
      obtain ⟨y, hy, he⟩ := h.spos (max η (φ x / 2)) ⟨lt_max_of_lt_right (by linarith [h2.1]), (max_lt hη (by linarith [h2.1])).trans h2.2⟩
      have hyx : y < x := by
        by_contra hn
        have := h.mpos.monotoneOn hx hy (not_lt.1 hn)
        rw [he] at this
        exact absurd (max_lt hη (by linarith [h2.1])) (not_lt.2 this)
      refine ⟨.right, x, ⟨h1, (hfin x).2 (by rw [hψ, h.eq x hx.ne']), by simpa [Side.ray, Side.sign] using hx, y, by simpa [Side.sign] using hyx, fun z hz => ?_⟩,
        fun z hz => ?_⟩
      · simp only [Side.sign, one_mul]
        rcases le_or_gt z 0 with h0 | h0
        · exact h0.trans (le_of_lt hy)
        · rw [hvis, h.eq z h0.ne'] at hz
          have h4 := hv _ (h.pos z h0) hz
          by_contra hn
          have := h.mpos hy h0 (not_le.1 hn)
          rw [he] at this
          linarith [le_max_left η (φ x / 2)]
      · obtain ⟨θ, hθ, rfl⟩ := hM z hz
        obtain ⟨t, ht, rfl⟩ := h.spos θ ⟨hθ.1, hθ.2.trans h2.2⟩
        refine ⟨t, h.eq t (ne_of_gt ht), by simpa [Side.ray, Side.sign] using ht, ?_⟩
        simp only [Side.sign, one_mul]
        by_contra hn
        exact absurd (h.mpos.monotoneOn hx ht (not_lt.1 hn)) (not_le.2 hθ.2)
    · obtain ⟨x, hx, rfl⟩ := h.sneg ψ h2
      have hx' : x < 0 := hx
      have hmid : (φ x + fullTurn) / 2 ∈ Ioo (φ x) fullTurn := ⟨by linarith [h2.2], by linarith [h2.2]⟩
      obtain ⟨y, hy, he⟩ := h.sneg (min η ((φ x + fullTurn) / 2)) ⟨h2.1.trans (lt_min hη hmid.1), (min_le_right _ _).trans_lt hmid.2⟩
      have hy' : y < 0 := hy
      have hyx : x < y := by
        by_contra hn
        have := h.mneg.monotoneOn hy hx (not_lt.1 hn)
        rw [he] at this
        exact absurd (lt_min hη hmid.1) (not_lt.2 this)
      refine ⟨.left, x, ⟨h1, (hfin x).2 (by rw [hψ, h.eq x hx'.ne]), by simpa [Side.ray, Side.sign] using hx, -y, by simpa [Side.sign] using hyx, fun z hz => ?_⟩,
        fun z hz => ?_⟩
      · simp only [Side.sign, neg_mul, one_mul]
        rcases le_or_gt 0 z with h0 | h0
        · linarith
        · rw [hvis, h.eq z h0.ne] at hz
          have h4 := hv _ (h.neg z h0) hz
          by_contra hn
          have := h.mneg h0 hy (by linarith [not_le.1 hn] : z < y)
          rw [he] at this
          linarith [min_le_left η ((φ x + fullTurn) / 2)]
      · obtain ⟨θ, hθ, rfl⟩ := hM z hz
        obtain ⟨t, ht, rfl⟩ := h.sneg θ ⟨h2.1.trans hθ.1, hθ.2⟩
        have ht' : t < 0 := ht
        refine ⟨t, h.eq t ht'.ne, by simpa [Side.ray, Side.sign] using ht, ?_⟩
        simp only [Side.sign, neg_mul, one_mul]
        by_contra hn
        exact absurd (h.mneg.monotoneOn ht hx (by linarith [not_lt.1 hn])) (not_le.2 hθ.1)

end Over

/-- **The last chart in terms of angles.** -/
theorem chartStep : ChartStep := by
  intro A w₀ I hA
  constructor
  · rintro ⟨h1, _, ⟨z, hz, rfl⟩, F, hF, hav, hsk⟩
    obtain ⟨a, rfl⟩ := N49_3Fin.exists_cis (mem_sphere_zero_iff_norm.1 hz)
    have hpi := Real.pi_pos
    set g := toIcoMod Real.two_pi_pos 0 (a - w₀) with hg
    have hgm : g ∈ Ico 0 (2 * π) := by have := toIcoMod_mem_Ico Real.two_pi_pos 0 (a - w₀); rwa [zero_add] at this
    have he : pt (cis a) = cpt (w₀ + g) := by
      have h2 : a = w₀ + g + (toIcoDiv Real.two_pi_pos 0 (a - w₀) : ℤ) * (2 * π) := by
        have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (a - w₀)
        rw [← hg, zsmul_eq_mul] at this; linarith
      show cpt a = _
      rw [h2]
      show pt (cis _) = pt (cis _)
      congr 1
      unfold cis
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨toIcoDiv Real.two_pi_pos 0 (a - w₀), by push_cast; ring⟩
    rw [he] at hF hav
    have hg0 : g ≠ 0 := fun h => N47_2Fin.strip_ne hF (by rw [h, add_zero])
    have hgi : g ∈ Ioo 0 fullTurn := ⟨lt_of_le_of_ne hgm.1 hg0.symm, hgm.2⟩
    obtain ⟨φ, hφ⟩ := exists_par hgi hF
    exact ⟨g, hA, hgi, hav, (hφ.over_iff hA).1 hsk⟩
  · rintro ⟨g, hL⟩
    have hpi := Real.pi_pos
    obtain ⟨ψ, hψ, -⟩ := hL.jump
    have hgm := hL.gap
    unfold fullTurn at hgm
    set u : ℂ := cis (π - g / 2) with hu
    have hga : π - g / 2 ∈ Ioo 0 π := ⟨by linarith [hgm.2], by linarith [hgm.1]⟩
    have huH : u ∈ H := by
      show 0 < u.im
      have : u.im = Real.sin (π - g / 2) := by rw [hu]; unfold cis; rw [Complex.exp_ofReal_mul_I_im]
      rw [this]; exact Real.sin_pos_of_pos_of_lt_pi hga.1 hga.2
    have harg : 2 * u.arg = 2 * π - g := by
      rw [hu, show cis (π - g / 2) = Complex.cos ((π - g / 2 : ℝ) : ℂ) + Complex.sin ((π - g / 2 : ℝ) : ℂ) * Complex.I from Complex.exp_mul_I _,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith [hga.1], hga.2.le⟩]
      ring
    have hS := strip_std huH w₀
    have e : cpt (w₀ - 2 * u.arg) = cpt (w₀ + g) := by
      rw [← cpt_two_pi]; congr 1; rw [harg]; unfold fullTurn; ring
    rw [e] at hS
    obtain ⟨φ, hφ⟩ := exists_par hL.gap hS
    exact ⟨by rw [hψ]; exact cpt_mem _, _, cpt_mem _, _, hS, hL.tog, (hφ.over_iff hA).2 hL.jump⟩

/-- **The pole may be moved a little.** -/
theorem moveStep : MoveStep := by
  intro A w₀ g M h
  obtain ⟨hA, hg, ⟨h0, he, C, hC, h0C, heC⟩, ψ, hψ, hov⟩ := h
  rw [N1_1.part_zero_one] at h0 he hC
  have hcl : IsClosed A.trace := N9_8.isClosed_trace A
  -- a round neighbourhood of the pole
  have hV : pt ⁻¹' A.traceᶜ ∈ 𝓝 (cis (w₀ + g)) := (hcl.isOpen_compl.preimage OnePoint.continuous_coe).mem_nhds he
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hc : Continuous fun g : ℝ => cis (w₀ + g) := continuous_cis.comp (continuous_const.add continuous_id)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 hc g ρ hρ
  have hoff : ∀ g', |g' - g| < δ → cpt (w₀ + g') ∉ A.trace := fun g' h => hball (hδ' g' (by rwa [Real.dist_eq]))
  -- the component at the pole
  set N := Metric.ball (cis (w₀ + g)) ρ ∩ D with hN
  have hNc : IsPreconnected (pt '' N) := (((convex_ball _ _).inter (convex_ball _ _)).isPreconnected).image _ OnePoint.continuous_coe.continuousOn
  have hNs : pt '' N ⊆ disc \ A.trace := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz.2, rfl⟩, hball hz.1⟩
  have hopen : IsOpen (pt '' Metric.ball (cis (w₀ + g)) ρ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  obtain ⟨p, hp, hpC⟩ := mem_closure_iff.1 heC _ hopen ⟨_, Metric.mem_ball_self hρ, rfl⟩
  obtain ⟨z₀, hz₀, hCe⟩ := hC
  have hCsub : C ⊆ disc \ A.trace := hCe ▸ connectedComponentIn_subset _ _
  have hpN : p ∈ pt '' N := by
    obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨z', hz', e⟩ := (hCsub hpC).1
    exact ⟨z, ⟨hz, by rw [← OnePoint.coe_injective e]; exact hz'⟩, rfl⟩
  have hNC : pt '' N ⊆ C := by
    rw [hCe] at hpC ⊢
    rw [connectedComponentIn_eq hpC]
    exact hNc.subset_connectedComponentIn hpN hNs
  have hpole : ∀ g', |g' - g| < δ → cpt (w₀ + g') ∈ closure C := fun g' h => by
    refine closure_mono hNC (image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ ?_))
    exact Metric.isOpen_ball.inter_closure ⟨hδ' g' (by rwa [Real.dist_eq]), RadSew.mem_closure_D_cis _⟩
  have hrun : ∀ x, x ∈ A.run '' Ico 0 1 → x ∈ A.trace := by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  have hnear : ∀ᶠ g' in 𝓝 g, |g' - g| < δ := by
    filter_upwards [Metric.ball_mem_nhds g hδ] with g' h
    rwa [Metric.mem_ball, Real.dist_eq] at h
  have hside : ∀ᶠ g' in 𝓝 g, (ψ < g → ψ < g') ∧ (g < ψ → g' < ψ) := by
    rcases lt_trichotomy ψ g with h | h | h
    · filter_upwards [Ioi_mem_nhds h] with g' h' using ⟨fun _ => h', fun h2 => absurd h (not_lt.2 h2.le)⟩
    · exact Eventually.of_forall fun g' => ⟨fun h' => absurd h h'.ne, fun h' => absurd h h'.ne'⟩
    · filter_upwards [Iio_mem_nhds h] with g' h' using ⟨fun h2 => absurd h (not_lt.2 h2.le), fun _ => h'⟩
  filter_upwards [hnear, hside, isOpen_Ioo.mem_nhds hg] with g' h1 h2 h3
  refine ⟨hA, h3, ⟨by rw [N1_1.part_zero_one]; exact h0, by rw [N1_1.part_zero_one]; exact hoff g' h1, C,
    by rw [N1_1.part_zero_one]; exact ⟨z₀, hz₀, hCe⟩, h0C, hpole g' h1⟩, ψ, hψ, ?_⟩
  have hmid : ∀ φ, cpt (w₀ + φ) ∈ A.run '' Ico 0 1 → ¬ |φ - g| < δ := fun φ hφ h => hoff φ h (hrun _ hφ)
  rcases hov with ⟨h4, ⟨η, hη, hv⟩, hM⟩ | ⟨h4, ⟨η, hη, hv⟩, hM⟩
  · refine Or.inl ⟨⟨h4.1, h2.1 h4.2⟩, ⟨η, hη, fun φ hφ hm => ?_⟩, hM⟩
    refine hv φ ⟨hφ.1, ?_⟩ hm
    by_contra hn
    refine hmid φ hm ?_
    have h5 := abs_lt.1 h1
    rw [abs_lt]; constructor <;> linarith [not_lt.1 hn, hφ.2]
  · refine Or.inr ⟨⟨h2.2 h4.1, h4.2⟩, ⟨η, hη, fun φ hφ hm => ?_⟩, hM⟩
    refine hv φ ⟨?_, hφ.2⟩ hm
    by_contra hn
    refine hmid φ hm ?_
    have h5 := abs_lt.1 h1
    rw [abs_lt]; constructor <;> linarith [not_lt.1 hn, hφ.1]

end IGBlueprint.Lib.N61_2Fin
