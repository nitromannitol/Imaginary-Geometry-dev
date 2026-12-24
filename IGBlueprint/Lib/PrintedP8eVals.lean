import IGBlueprint.S25Bank
import IGBlueprint.Lib.N4_1DiffMean
import IGBlueprint.Lib.N4_1GapForce
import IGBlueprint.Lib.N62_8FinRdMean
import IGBlueprint.Lib.N27_1CapRepresent
import IGBlueprint.Lib.PrintedP8eFlap

/-!
# The pieces of the bank values

The field seen from a later time of the line reads the heights of the later word, and the difference of
two harmonic fields which is odd across the arcs of the line tends to zero at them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ContDiff

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N27_4Fin
  IGBlueprint.Lib.N4_1Diff IGBlueprint.Lib.N59_2Fin IGBlueprint.Lib.N62_8Fin InteractingSLE
  QuantumZipper

/-- A continuous function which represents a field is determined by it. -/
theorem eqOn_of_rep {g : HField} {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ QuantumZipper.H)
    {u v : ℂ → ℝ} (hu : ContinuousOn u A) (hv : ContinuousOn v A) (h1 : Represents g A u)
    (h2 : Represents g A v) : EqOn u v A := by
  have h0 : ∀ᵐ x : ℂ, x ∈ A → (u - v) x = 0 := by
    refine hA.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hu.sub hv).locallyIntegrableOn hA.measurableSet) fun f hf hfc hfs => ?_
    have he : ∀ z, asTest hWin f z = f z := fun z =>
      N4_7Inv.asTest_apply_of f hf hfc (show tsupport f ⊆ points hWin from hfs.trans hAH) z
    have hfun : (asTest hWin f : ℂ → ℝ) = f := funext he
    have hts : tsupport (asTest hWin f : ℂ → ℝ) ⊆ A := by rw [hfun]; exact hfs
    have e := (h1 _ hts).symm.trans (h2 _ hts)
    simp only [he] at e
    have hi : ∀ {m : ℂ → ℝ}, ContinuousOn m A → Integrable fun z => m z * f z := by
      intro m hm
      refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport f)
        (((hm.mono hfs).mul hf.continuous.continuousOn).integrableOn_compact hfc) fun z hz => ?_
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    calc (∫ x, f x • (u - v) x) = ∫ x, (u x * f x - v x * f x) := by
          congr 1; funext x; simp only [Pi.sub_apply, smul_eq_mul]; ring
      _ = 0 := by rw [integral_sub (hi hu) (hi hv), e, sub_self]
  have h3 : u =ᵐ[volume.restrict A] v := by
    refine (ae_restrict_iff' hA.measurableSet).2 (h0.mono fun x hx hxA => ?_)
    exact sub_eq_zero.1 (hx hxA)
  exact Measure.eqOn_open_of_ae_eq h3 hA hu hv

theorem reads_of_rep {w : Word} (hw : w.ordered) {k : ℝ} {g : HField}
    (hg : Represents g QuantumZipper.H (w.mean k)) : Reads k w g := by
  intro s J q hO K hK hKH hKJ Φ hΦ ⟨c, hc⟩
  have hs : ∀ n, tsupport (thinTest (Φ n) n) ⊆ points hWin := fun n => by
    refine (thin_tsupport hK (hΦ n)).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    show 0 < (N59_2Fin.sq (tn n) z).im
    rw [sq_im]; exact mul_pos (tn_pos n) (hKH hz)
  refine ⟨Eventually.of_forall hs, ?_⟩
  refine (mean_thin hw (k := k) hO hK hKH hKJ hΦ hc).congr fun n => ?_
  have h1 : (asTest hWin (thinTest (Φ n) n) : ℂ → ℝ) = thinTest (Φ n) n :=
    funext fun z => asTest_thin (hs n) z
  rw [hg (asTest hWin (thinTest (Φ n) n)) (by rw [h1]; exact hs n), h1]

variable {w : Word} {a : Stage} {T : ℝ≥0}

theorem activeMean_cont (h : Reg w a) (k : ℝ) :
    ContinuousOn (activeMean k w a T) (QuantumZipper.H \ fwdHull a.toDrive.realDriver T) := by
  intro z hz
  have hW := drv_cont h
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have h1 : ContinuousAt (fwdMap a.toDrive.realDriver T) z :=
    (FwdHolo.hasDerivAt_fwdMap hW hT hz).continuousAt
  have h2 : 0 < (fwdMap a.toDrive.realDriver T z).im :=
    Thm11Asm.MeasCont.fwdMap_im_pos_of_not_mem_fwdHull hW hz.1 hT hz.2 ⟨hT, le_rfl⟩
  have h3 : ContinuousAt ((a.reword w T).mean k) (fwdMap a.toDrive.realDriver T z) :=
    ((N4_1.mean_spec' k (a.reword w T)).1 _ h2).1.continuousAt
  have h4 : ContinuousAt (logDerivFwd a.toDrive.realDriver T) z :=
    N6_3Arg.continuousAt_logDerivFwd hW hT hz
  exact ((ContinuousAt.comp (g := (a.reword w T).mean k) h3 h1).sub
    (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp h4))).continuousWithinAt

/-- The field seen from a later time of the line has the mean of the later word. -/
theorem active_rep (h : Reg w a) {k : ℝ} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life) {g : HField}
    (hg : Represents g (QuantumZipper.H \ fwdHull a.toDrive.realDriver T) (activeMean k w a T)) :
    Represents (a.active k g T) QuantumZipper.H ((a.reword w T).mean k) := by
  have hW := drv_cont h
  have hW0 := drv_zero h
  have hT' : (0 : ℝ) ≤ T := T.coe_nonneg
  have hF := zip_flap h hT0 hT
  have he : EqOn (a.unzip T) (zipMap a T) QuantumZipper.H := fun z hz => (zip_eq h hT hz).symm
  have hm : MapsTo (a.unzip T) QuantumZipper.H (QuantumZipper.H \ fwdHull a.toDrive.realDriver T) :=
    fun z hz => RS.fwdMapInv_mem_compl_fwdHull hW hW0 hT' hz
  have hinv : ∀ z ∈ QuantumZipper.H, fwdMap a.toDrive.realDriver T (a.unzip T z) = z :=
    fun z hz => RS.fwdMap_fwdMapInv hW hW0 hT' hz
  have hd : DifferentiableOn ℂ (a.unzip T) QuantumZipper.H :=
    (hF.diff.mono subset_rfl).congr he
  have hi : InjOn (a.unzip T) QuantumZipper.H := fun x hx y hy hxy => by
    rw [← hinv x hx, ← hinv y hy, hxy]
  have himg : a.unzip T '' QuantumZipper.H =
      QuantumZipper.H \ fwdHull a.toDrive.realDriver T := by
    refine Subset.antisymm hm.image_subset fun z hz => ?_
    exact ⟨fwdMap a.toDrive.realDriver T z,
      Thm11Asm.MeasCont.fwdMap_im_pos_of_not_mem_fwdHull hW hz.1 hT' hz.2 ⟨hT', le_rfl⟩,
      RS.fwdMapInv_fwdMap hW hW0 hT' hz⟩
  have hd0 : ∀ z ∈ QuantumZipper.H, deriv (a.unzip T) z ≠ 0 := by
    intro z hz h0
    have h1 : HasDerivAt (a.unzip T) (deriv (a.unzip T) z) z :=
      (hd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).hasDerivAt
    have h2 := (FwdHolo.hasDerivAt_fwdMap hW hT' (hm hz)).comp z h1
    have h3 : HasDerivAt (fun x => x) (Complex.exp (logDerivFwd a.toDrive.realDriver T
        (a.unzip T z)) * deriv (a.unzip T) z) z :=
      h2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds hz)
        fun u hu => (hinv u hu).symm)
    have h4 := h3.unique (hasDerivAt_id z)
    rw [h0, mul_zero] at h4
    exact zero_ne_one h4
  have hgc : ContinuousOn (fun z => chi k * (logDerivFwd a.toDrive.realDriver T (a.unzip T z)).im)
      QuantumZipper.H := by
    intro z hz
    have h1 : ContinuousAt (a.unzip T) z :=
      (hd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).continuousAt
    have h2 := N6_3Arg.continuousAt_logDerivFwd hW hT' (hm hz)
    exact (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
      (ContinuousAt.comp (g := logDerivFwd a.toDrive.realDriver T) h2 h1))).continuousWithinAt
  have hrep : Represents g (a.unzip T '' QuantumZipper.H) (activeMean k w a T) := by
    rw [himg]; exact hg
  have key := N27_1.CapRepresent.represents_pullAdd (U := hWin) (V := hWin) (f := a.unzip T)
    (g := fun z => chi k * (logDerivFwd a.toDrive.realDriver T (a.unzip T z)).im)
    (h := g) (A := QuantumZipper.H) (u := activeMean k w a T) hd hi (fun z hz => (hm hz).1) hd0 hgc
    hrep ((activeMean_cont h k).comp hd.continuousOn hm)
  intro φ hφ
  show pullAdd hWin (a.unzip T)
    (fun z => chi k * (logDerivFwd a.toDrive.realDriver T (a.unzip T z)).im) g φ = _
  rw [key φ hφ]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ QuantumZipper.H
  · have h1 : activeMean k w a T (a.unzip T z) = (a.reword w T).mean k z -
        chiC k * (logDerivFwd a.toDrive.realDriver T (a.unzip T z)).im := by
      show (a.reword w T).mean k (fwdMap a.toDrive.realDriver T (a.unzip T z)) - _ = _
      rw [hinv z hz]
    have h2 : chi k = chiC k := rfl
    simp only [h1, h2, sub_add_cancel]
  · have h1 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hc => hz (hφ hc)
    simp only [h1, mul_zero]

/-- A difference which is odd across every arc unzipped to the line vanishes at the line. -/
theorem odd_zero {G : ℂ → ℂ} {p δ : ℝ} (hRH : RH G p δ)
    (hlow : ∀ z ∈ ball (p : ℂ) δ, z.im < 0 → (G z).im < 0)
    (hup : ∀ z ∈ ball (p : ℂ) δ, 0 < z.im → 0 < (G z).im)
    (hre : ∀ z ∈ ball (p : ℂ) δ, 0 < (deriv G z).re) {Φ : ℂ → ℂ} {W : ℝ → ℝ} {t : ℝ}
    (hinv : ∀ z ∈ ball (p : ℂ) δ, 0 < z.im → fwdMapInv W t (G z) = Φ z) {O : Set ℂ}
    (hO : ∀ z ∈ ball (p : ℂ) δ, 0 < z.im → Φ z ∈ O) {e : ℂ → ℝ}
    (hodd : ∀ q ρ : ℚ, 0 < (ρ : ℝ) → ∀ f : ℂ → ℂ,
      (∀ z : ℂ, 0 < z.im → f z = fwdMapInv W t ((q : ℝ) + (ρ : ℝ) * z)) → MapsTo f (halfDisk 1) O →
      ∀ u ∈ Ioo (0 : ℝ) 1, oddAcross u (fun z => e (f z)))
    {x : ℝ} (hx : (x : ℂ) ∈ ball (p : ℂ) δ) :
    Tendsto (fun z => e (Φ z)) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) := by
  set y : ℝ := (G x).re with hy
  have hGx : G x = (y : ℂ) := Complex.ext (by simp [hy]) (by simp [hRH.real x hx])
  have hne : deriv G x ≠ 0 := fun h0 => by
    have := hre x hx; rw [h0] at this; exact lt_irrefl _ this
  have hsd : HasStrictDerivAt G (deriv G x) x :=
    (hRH.diff.analyticAt (isOpen_ball.mem_nhds hx)).hasStrictDerivAt
  have himg : G '' ball (p : ℂ) δ ∈ 𝓝 (y : ℂ) := by
    rw [← hGx, ← hsd.map_nhds_eq hne]
    exact image_mem_map (isOpen_ball.mem_nhds hx)
  obtain ⟨η, hη, hηG⟩ := Metric.mem_nhds_iff.1 himg
  obtain ⟨ρ, hρ0, hρ⟩ := exists_rat_btwn (show (0 : ℝ) < η / 2 by positivity)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y - ρ / 4 < y + ρ / 4 by linarith)
  have hq : |(q : ℝ) - y| < ρ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
  set f : ℂ → ℂ := fun z => fwdMapInv W t ((q : ℝ) + (ρ : ℝ) * z) with hf
  have hback : ∀ z ∈ halfDisk 1, ∃ v ∈ ball (p : ℂ) δ, 0 < v.im ∧
      G v = ((q : ℝ) : ℂ) + (ρ : ℝ) * z := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using mem_ball_zero_iff.1 hz.2
    have hzim : 0 < z.im := hz.1
    set c : ℂ := ((q : ℝ) : ℂ) + (ρ : ℝ) * z with hc
    have hcim : 0 < c.im := by
      have : c.im = ρ * z.im := by simp [hc]
      rw [this]; exact mul_pos hρ0 hzim
    have hcb : c ∈ ball (y : ℂ) η := by
      rw [mem_ball, dist_eq_norm]
      have h1 : c - y = (((q : ℝ) - y : ℝ) : ℂ) + (ρ : ℝ) * z := by
        rw [hc]; push_cast; ring
      rw [h1]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hρ0]
      have h2 : (ρ : ℝ) * ‖z‖ ≤ ρ := by nlinarith
      linarith
    obtain ⟨v, hv, hve⟩ := hηG hcb
    refine ⟨v, hv, ?_, hve⟩
    rcases lt_trichotomy v.im 0 with h1 | h1 | h1
    · have := hlow v hv h1; rw [hve] at this; exact absurd this (not_lt.2 hcim.le)
    · have h2 : v = (v.re : ℂ) := Complex.ext (by simp) (by simp [h1])
      have h3 := hRH.real v.re (h2 ▸ hv)
      rw [← h2, hve] at h3
      exact absurd h3 hcim.ne'
    · exact h1
  have hfm : MapsTo f (halfDisk 1) O := by
    intro z hz
    obtain ⟨v, hv, hvim, hve⟩ := hback z hz
    have h1 : f z = Φ v := by
      show fwdMapInv W t _ = _
      rw [← hve]; exact hinv v hv hvim
    rw [h1]; exact hO v hv hvim
  obtain ⟨U, hU, hUe, hUo⟩ := hodd q ρ hρ0 f (fun z _ => rfl) hfm (1 / 2) ⟨by norm_num, by norm_num⟩
  set t0 : ℝ := (y - q) / ρ with ht0
  have ht0' : |t0| < 1 / 4 := by
    rw [ht0, abs_div, abs_of_pos hρ0, div_lt_iff₀ hρ0, abs_sub_comm]
    linarith
  have ht0b : (t0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hU0 : U t0 = 0 := by
    have h1 := hUo t0 ht0b
    rw [show star (t0 : ℂ) = t0 from Complex.conj_ofReal t0] at h1
    linarith
  set m : ℂ → ℂ := fun z => (G z - (q : ℝ)) / (ρ : ℝ) with hm
  have hmx : m x = t0 := by
    simp only [hm, hGx, ht0]; push_cast; ring
  have hmc : ContinuousAt m x :=
    ((hRH.diff.differentiableAt (isOpen_ball.mem_nhds hx)).continuousAt.sub
      continuousAt_const).div_const _
  have hUm : Tendsto (fun z => U (m z)) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) := by
    have h1 : ContinuousAt U (m x) := by rw [hmx]; exact (hU _ ht0b).1.continuousAt
    have h2 := (ContinuousAt.comp (g := U) (f := m) h1 hmc).continuousWithinAt
      (s := QuantumZipper.H)
    have h3 : U (m x) = 0 := by rw [hmx, hU0]
    rw [← h3]; exact h2
  refine hUm.congr' ?_
  have h1 : ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), z ∈ ball (p : ℂ) δ :=
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx)
  have h2 : ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), m z ∈ ball (0 : ℂ) (1 / 2) := by
    refine nhdsWithin_le_nhds (hmc.preimage_mem_nhds (isOpen_ball.mem_nhds ?_))
    rw [hmx]; exact ht0b
  filter_upwards [h1, h2, self_mem_nhdsWithin] with z hzb hzm hzH
  have hzim : 0 < z.im := hzH
  have hmz : m z = (G z - (q : ℝ)) / (ρ : ℝ) := rfl
  have hGz : 0 < (G z).im := hup z hzb hzim
  have hmim : 0 < (m z).im := by
    rw [hmz, Complex.div_ofReal_im]
    simpa using div_pos hGz hρ0
  have h4 : f (m z) = Φ z := by
    show fwdMapInv W t _ = _
    have : ((q : ℝ) : ℂ) + (ρ : ℝ) * m z = G z := by
      have h5 : ((ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ0.ne'
      rw [hmz]; field_simp; ring
    rw [this]; exact hinv z hzb hzim
  show U (m z) = e (Φ z)
  rw [hUe ⟨hmim, hzm⟩]
  show e (f (m z)) = e (Φ z)
  rw [h4]

end IGBlueprint.PrintedIV.Segment
