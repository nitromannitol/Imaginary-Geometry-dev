import IGBlueprint.Lib.N31_1FinN1Stm
import IGBlueprint.Lib.N31_1FinN1Ac
import IGBlueprint.Lib.N31_1FinN1End
import IGBlueprint.Lib.N27_1Q11
import IGBlueprint.Lib.N27_1Q12

/-!
# Node 31.1, piece N1: a landing point outside a null set

`lands_null_zero`: the landing point of the ray from `i` in the half-plane is almost surely outside a given Lebesgue null
set. A small rotation about `i` changes the law of the field near the base only by an absolutely continuous factor
(`ac_turn`), it turns the landing point (`sees_land`), and for almost every angle the turned point is outside the null
set (`null_turns`). `wallTrialSet`, `wallTrialOff`: the trials of node 27.1 off a null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N31_1FinN1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Nice Sees Lands lands_null lands_not_null rec_law exists_level₀ stdAe_nice good_flow)
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR Fine measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N22_1Fin (StdAe Good rayCode)
open IGBlueprint.Lib.N28_4Fin (cw)
open IGBlueprint.Lib.N27_1Q4 (rayKer)
open IGBlueprint.Lib.N27_1Q11 (seenA measurable_seenA law_seenA stopC mod_level)

local notation "V₀" => around hWin Complex.I

variable {k c : ℝ} {d : Side} {N : Set ℝ}

theorem Lands.mono {J J' : Set ℝ} (h : J ⊆ J') {g : Ray} (hg : Lands k d J g) : Lands k d J' g := by
  obtain ⟨h1, h2, x, hx, h3⟩ := hg
  exact ⟨h1, h2, x, h hx, h3⟩

/-! ### The law of the model ray -/

section Law

/-- The law of the ray and the field in the half-plane. -/
def mdl (k c : ℝ) : Measure (MaxPair V₀) := maximal (.flow k 0 0) V₀ fun _ => c

theorem mdl_prob (hk : flowing k) (c : ℝ) : IsProbabilityMeasure (mdl k c) := by
  obtain ⟨n₀, hn₀⟩ := exists_level₀
  exact (rec_law (μ := c) hk hn₀).1

theorem mdl_nice (hk : flowing k) (c : ℝ) : ∀ᵐ x ∂mdl k c, Nice V₀ x.1 := by
  obtain ⟨n₀, hn₀⟩ := exists_level₀
  exact (rec_law (μ := c) hk hn₀).2.2.1.mono fun x hx => ⟨hx.1, hx.2⟩

theorem mdl_std (hk : flowing k) (c : ℝ) : StdAe (mdl k c) :=
  N26_1Fin.stdAe_max ((mdl_nice hk c).mono fun _ hx => hx.good)

theorem ray_nice (hk : flowing k) (c : ℝ) : ∀ᵐ g ∂(mdl k c).map Prod.fst, Nice V₀ g := by
  have := mdl_prob hk c
  have h1 : StdAe ((mdl k c).map Prod.fst) := stdAe_nice ((ae_map_iff measurable_fst.aemeasurable
    N27_1Q12.measurableSet_good).2 ((mdl_nice hk c).mono fun x hx => hx.good))
  exact N22_1Fin.ae_map_of_ae' measurable_fst (mdl_std hk c) h1 (mdl_nice hk c)

/-- A Borel set of fine landing rays with a Borel set of codes, which contains almost all rays that land in `J`. -/
theorem exists_set (hk : flowing k) (c : ℝ) (d : Side) {J : Set ℝ} (hJ : MeasurableSet J) :
    ∃ S : Set Ray, MeasurableSet S ∧ MeasurableSet (encR '' S) ∧ (∀ g ∈ S, Fine V₀ g ∧ Lands k d J g) ∧
      ∀ᵐ x ∂mdl k c, Lands k d J x.1 → x.1 ∈ S := by
  have := mdl_prob hk c
  have hn := ray_nice hk c
  have hN : NullMeasurableSet {g | Nice V₀ g} ((mdl k c).map Prod.fst) :=
    (MeasurableSet.univ.nullMeasurableSet).congr (hn.mono fun g h => propext ⟨fun _ => h, fun _ => trivial⟩)
  obtain ⟨S, hS, hSm, hSe⟩ := (hN.inter (lands_null (stdAe_nice (hn.mono fun g h => h.good)) hn k d
    hJ)).exists_measurable_subset_ae_eq
  refine ⟨S, hSm, N27_1Q12.measurableSet_codes hSm fun g hg => (hS hg).1.good,
    fun g hg => ⟨(hS hg).1.fine, (hS hg).2⟩, ?_⟩
  filter_upwards [mdl_nice hk c, ae_of_ae_map measurable_fst.aemeasurable hSe] with x h1 h2 h3
  have h4 : S x.1 = ({g | Nice V₀ g} ∩ {g | Lands k d J g}) x.1 := h2
  exact h4.mpr ⟨h1, h3⟩

end Law

/-! ### The conditional law of the ray given the field -/

theorem seen_top (x : MaxPair V₀) : seenA hWin x = N27_1Q11.homeF x.2 := N28_2Fin.restrict_self _

theorem law_seen (hk : flowing k) (c : ℝ) : (mdl k c).map (seenA hWin) = gffLaw hWin fun _ => c := by
  rw [← N27_1Q11.law_homeF (good_flow hk) c]
  exact congrArg (fun f => Measure.map f (mdl k c)) (funext seen_top)

theorem gff_prob (hk : flowing k) (c : ℝ) : IsProbabilityMeasure (gffLaw hWin fun _ => c) := by
  have := mdl_prob hk c
  rw [← law_seen hk c]
  infer_instance

theorem half_ne_top : hWin ≠ ⊤ := fun h => by
  have h1 : (0 : ℂ) ∈ points hWin := by rw [h]; exact mem_univ _
  exact lt_irrefl (0 : ℝ) h1

theorem disc_sc : IsSimplyConnected (halfDisk 2) := by
  have h1 : Convex ℝ (halfDisk 2) := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have hI : Complex.I ∈ halfDisk 2 :=
    ⟨show 0 < Complex.I.im by simp, by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num⟩
  have : ContractibleSpace (halfDisk 2) := h1.contractibleSpace ⟨_, hI⟩
  exact (inferInstance : SimplyConnectedSpace (halfDisk 2))

/-- The conditional law of the coded ray given the field. -/
theorem exists_kernel (hk : flowing k) (c : ℝ) : ∃ K : Kernel (Fld hWin) RayStd, IsMarkovKernel K ∧
    (∀ p : Fld hWin × RayStd → Prop, (∀ᵐ x ∂mdl k c, p (seenA hWin x, encR x.1)) →
      ∀ᵐ u ∂gffLaw hWin fun _ => c, ∀ᵐ s ∂K u, p (u, s)) ∧
    ∀ a b, (0 : ℂ) ∈ points (cw a) → IsConnected (points (cw a)) → insideCompactly (cw a) (cw b) →
      insideCompactly (cw b) V₀ → ∀ᵐ u ∂gffLaw hWin fun _ => c, (K u).map (stopC V₀ (cw a)) =
        rayKer (good_flow hk) (cw a) (cw b) (moveField (cw b) Complex.I 0 u) := by
  have := mdl_prob hk c
  have := gff_prob hk c
  have := N27_1Q12.polish_rayStd
  have hF : StandardBorelSpace (Fld hWin) := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty RayStd := ⟨fun n => encR (fun _ => default) n⟩
  have h1 : Measurable (seenA hWin) := measurable_seenA le_rfl
  have h2 : Measurable fun x : MaxPair V₀ => encR x.1 := measurable_encR.comp measurable_fst
  set K : Kernel (Fld hWin) RayStd := condDistrib (fun x => encR x.1) (seenA hWin) (mdl k c) with hK
  have hG : N21_2Fin.GivenL (mdl k c) (seenA hWin) (fun x => encR x.1) K :=
    N21_2Fin.givenL_of_map_eq h1.aemeasurable h2.aemeasurable
      (compProd_map_condDistrib h1.aemeasurable h2.aemeasurable).symm
  refine ⟨K, inferInstance, fun p hp => ?_, fun a b h0 hc hab hb => ?_⟩
  · have h3 : ∀ᵐ y ∂(mdl k c).map fun x => (seenA hWin x, encR x.1), p y :=
      N22_1Fin.ae_map_of_ae' (h1.prodMk h2) (mdl_std hk c)
        ⟨Fld hWin × RayStd, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩ hp
    rw [hG.map_eq, law_seen hk c] at h3
    exact Measure.ae_ae_of_ae_compProd h3
  · have h3 := mod_level (good_flow hk) c le_rfl hG h0 hc hab hb
    rwa [← law_seenA (good_flow hk) c le_rfl, show (maximal (.flow k 0 0) V₀ fun _ => c).map (seenA hWin) = _ from
      law_seen hk c] at h3

/-! ### The landing point -/

/-- Undoing a rotation on the real line. -/
theorem unturn {s x : ℝ} (h : 1 - s * x ≠ 0) :
    1 + s * ((x + s) / (1 - s * x)) ≠ 0 ∧ ((x + s) / (1 - s * x) - s) / (1 + s * ((x + s) / (1 - s * x))) = x := by
  set y := (x + s) / (1 - s * x) with hy
  have hy' : y * (1 - s * x) = x + s := div_mul_cancel₀ _ h
  have h1 : 1 + s * y ≠ 0 := by
    have h2 : (1 + s * y) * (1 - s * x) = 1 + s ^ 2 := by linear_combination s * hy'
    have h3 : (0 : ℝ) < 1 + s ^ 2 := by positivity
    exact fun h => h3.ne' (by rw [← h2, h, zero_mul])
  refine ⟨h1, ?_⟩
  rw [div_eq_iff h1]
  linear_combination hy'

/-- **The landing point is almost surely outside a given null set.** -/
theorem lands_null_zero (hk : flowing k) (c : ℝ) (d : Side) (hN : volume N = 0) :
    ∀ᵐ x ∂mdl k c, ¬ Lands k d N x.1 := by
  have := mdl_prob hk c
  set M := toMeasurable volume N with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM0 : volume M = 0 := by rw [hM, measure_toMeasurable, hN]
  obtain ⟨S, hSm, hSc, hSl, hSe⟩ := exists_set hk c d hMm
  have hp := good_flow hk
  have hpt := N27_1Q3.points_hCap 2
  have hI2 : Complex.I ∈ halfDisk 2 :=
    ⟨show 0 < Complex.I.im by simp, by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num⟩
  have hAb : Bornology.IsBounded (points (hCap 2)) := by
    rw [hpt]; exact isBounded_ball.subset inter_subset_right
  have := N27_1Q12.polish_rayStd
  obtain ⟨G, hG, -, hGp, hread⟩ := N27_1Q11.exists_reader hk hp c (cap_le 2) (hpt ▸ hI2)
    (hpt ▸ disc_sc) hAb hSc.analyticSet fun g hg => (hSl g hg).1
  obtain ⟨X, hX, hXe⟩ := exists_point k
  obtain ⟨K, hKm, hKp, hKl⟩ := exists_kernel hk c
  -- a good rotation
  let p : RayStd → ℝ → Prop := fun r s => ¬ (1 + s * X (decR r) ≠ 0 ∧
    (X (decR r) - s) / (1 + s * X (decR r)) ∈ M)
  have hpm : MeasurableSet {y : RayStd × ℝ | p y.1 y.2} := by
    have h1 : Measurable fun y : RayStd × ℝ => X (decR y.1) := hX.comp (measurable_decR.comp measurable_fst)
    have h2 : Measurable fun y : RayStd × ℝ => 1 + y.2 * X (decR y.1) := (measurable_snd.mul h1).const_add 1
    exact ((h2 (measurableSet_singleton 0).compl).inter (((h1.sub measurable_snd).div h2) hMm)).compl
  have h2 : Measurable fun x : MaxPair V₀ => encR x.1 := measurable_encR.comp measurable_fst
  have hQ : IsProbabilityMeasure ((mdl k c).map fun x => encR x.1) := inferInstance
  have h3 : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ r ∂(mdl k c).map (fun x => encR x.1), p r s :=
    (Measure.ae_ae_comm hpm).1 (ae_of_all _ fun r => by
      rw [ae_iff]
      simpa only [p, not_not] using null_turns hM0 (X (decR r)))
  obtain ⟨s, hs, hsI⟩ := (Measure.dense_of_ae h3).exists_mem_open isOpen_Ioo
    ⟨0, (by constructor <;> norm_num : (0 : ℝ) ∈ Ioo (-(1 / 8)) (1 / 8))⟩
  have hs8 : |s| ≤ 1 / 8 := (abs_lt.2 hsI).le
  -- the reader in the turned coordinate
  have m1 : MapsTo (rot s) (points (hCap 2)) (points hWin) := fun z hz => by
    rw [hpt] at hz
    exact rot_H hs8 ((halfDisk_norm hz).trans (by norm_num)) hz.1
  have d1 : DifferentiableOn ℂ (rot s) (points (hCap 2)) := hpt ▸ rot_diff hs8 (by norm_num)
  have i1 : InjOn (rot s) (points (hCap 2)) := hpt ▸ rot_inj hs8 (by norm_num)
  have l1 : Lift (points (hCap 2)) (rot s) (lft s) := hpt ▸ lft_lift hs8 (by norm_num)
  have e1 : (fun w => lft s w - 0) = lft s := funext fun w => sub_zero _
  have hprob := gff_prob hk c
  have hnice : ∀ᵐ u ∂gffLaw hWin fun _ => c, ∀ᵐ r ∂K u, Nice V₀ (decR r) :=
    hKp (fun y => Nice V₀ (decR y.2)) ((mdl_nice hk c).mono fun x hx => by
      show Nice V₀ (decR (encR x.1))
      rwa [decR_encR hx.good])
  have h4 := hread (LQGMetric.zbAdmissible_of_subset_H subset_rfl) half_ne_top (θ := 0) d1 i1 m1
    (rot_I s) l1 (μ := gffLaw hWin fun _ => c) (K := K) (hnice.mono fun u hu => hu.mono fun r hr => hr.fine)
    (fun a b h0 hc hab hcl => by
      rw [zero_mul]
      refine hKl a b h0 hc hab ⟨N28_4Fin.compact_cw b, fun w hw => N25_1Fin.mem_around.2 ?_⟩
      obtain ⟨v, hv, he⟩ := hcl w hw
      rw [← he]; exact m1 hv)
    (by rw [e1]; exact turn_ac hs8 c (chi k) (by norm_num) (by norm_num))
  rw [e1] at h4
  -- it vanishes
  have h5 : ∀ᵐ u ∂gffLaw hWin fun _ => c, G (coordField (hCap 2) (rot s) (lft s) (chi k) u) = 0 := by
    have h6 : ∀ᵐ u ∂gffLaw hWin fun _ => c, ∀ᵐ r ∂K u, p r s :=
      hKp (fun y => p y.2 s) (ae_of_ae_map h2.aemeasurable hs)
    filter_upwards [h4, h6, hnice] with u h7 h8 h9
    refine le_antisymm (h7.trans (le_of_eq (measure_eq_zero_iff_ae_notMem.2 ?_))) zero_le
    filter_upwards [h8, h9] with r h10 h11 ⟨g, hg, hsee⟩
    obtain ⟨x, hx, hx2, hlim⟩ := sees_land hs8 (hSl g hg).1 h11.fine (hSl g hg).2 hsee
    have h12 := hXe _ h11 _ hlim
    have h13 : 1 - s * x ≠ 0 := fun h => by
      have h14 := den_ne hs8 (z := (x : ℂ)) (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
      exact h14 (by exact_mod_cast h)
    obtain ⟨h15, h16⟩ := unturn h13
    exact h10 (by rw [h12, h16]; exact ⟨h15, hx⟩)
  have hfm : Measurable (coordField (hCap 2) (rot s) (lft s) (chi k) : Fld hWin → Fld (hCap 2)) :=
    N27_1Fin.coord_meas (chi k) d1 i1 m1 l1.1
  have hG0 : MeasurableSet {v | G v = 0} := hG (measurableSet_singleton 0)
  have h6 := (ac_turn hs8 c (chi k)).ae_le ((ae_map_iff hfm.aemeasurable hG0).2 h5)
  have h7 := ae_of_ae_map (N2_3R.measurable_restrictField (cap_le 2)).aemeasurable h6
  have h8 : ∫⁻ h, G (restrictField (hCap 2) h) ∂gffLaw hWin (fun _ => c) = 0 := by
    rw [lintegral_congr_ae h7]; exact lintegral_zero
  have h9 : mdl k c {x | x.1 ∈ S} = 0 := le_antisymm (hGp.trans h8.le) zero_le
  filter_upwards [hSe, measure_eq_zero_iff_ae_notMem.1 h9] with x h10 h11 h12
  exact h11 (h10 (Lands.mono (subset_toMeasurable _ _) h12))

/-! ### The trials -/

/-- The common form: one Borel set of rays for each null set. -/
theorem exists_trial (hk : flowing k) (e : Side) {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) :
    ∃ p : ℝ≥0∞, 0 < p ∧ ∀ N : Set ℝ, volume N = 0 → ∃ S : Set Ray, MeasurableSet S ∧ MeasurableSet (encR '' S) ∧
      (∀ g ∈ S, Fine V₀ g ∧ Lands k e (J \ N) g) ∧ p ≤ mdl k (e.sign * lam k) {x | x.1 ∈ S} := by
  refine ⟨mdl k (e.sign * lam k) {x | Lands k e J x.1}, pos_iff_ne_zero.2 (lands_not_null hk e hJ h0),
    fun N hN => ?_⟩
  have hM0 : volume (toMeasurable volume N) = 0 := by rw [measure_toMeasurable, hN]
  obtain ⟨S, hSm, hSc, hSl, hSe⟩ := exists_set hk (e.sign * lam k) e
    (hJ.measurableSet.diff (measurableSet_toMeasurable volume N))
  refine ⟨S, hSm, hSc, fun g hg => ⟨(hSl g hg).1,
    Lands.mono (sdiff_subset_sdiff_right (subset_toMeasurable _ _)) (hSl g hg).2⟩, measure_mono_ae ?_⟩
  filter_upwards [hSe, lands_null_zero hk (e.sign * lam k) e hM0] with x h1 h2 h3
  obtain ⟨h4, h5, x', hx', h6⟩ := h3
  exact h1 ⟨h4, h5, x', ⟨hx', fun h => h2 ⟨h4, h5, x', h, h6⟩⟩, h6⟩

/-- **The wall trial off a null set, as a set of rays.** -/
theorem wallTrialSet (hk : flowing k) (e : Side) {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) :
    WallTrialSet k e J := by
  have := N27_1Q12.polish_rayStd
  obtain ⟨p, hp, h⟩ := exists_trial hk e hJ h0
  refine ⟨p, hp, fun N hN => ?_⟩
  obtain ⟨S, -, hSc, hSl, hS⟩ := h N hN
  exact ⟨S, hSc.analyticSet, hSl, hS⟩

/-- **The wall trial off a null set.** -/
theorem wallTrialOff (hk : flowing k) (e : Side) {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) :
    WallTrialOff k e J := by
  obtain ⟨p, hp, h⟩ := exists_trial hk e hJ h0
  refine ⟨p, hp, fun N hN => ?_⟩
  obtain ⟨S, hSm, -, hSl, hS⟩ := h N hN
  exact ⟨Prod.fst ⁻¹' S, measurable_fst hSm, hS, fun x hx => (hSl _ hx).2⟩

end IGBlueprint.Lib.N31_1FinN1
