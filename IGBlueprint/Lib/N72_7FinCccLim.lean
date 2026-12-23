import IGBlueprint.Lib.N72_7FinCcnLau
import IGBlueprint.Lib.N72_7FinAcnThn
import IGBlueprint.Lib.N27_1Q3
import IGBlueprint.Lib.N4_6FieldCompose

/-!
# Node 72.7, `CcpCut`: the boundary value on the negative line fixes the constant

`CLim h`: along one sequence of thin tests near the point `-1` the field on `capWin` has the limit `h`. It holds almost surely for the data of the corner (`corner_lim`) and
for the outward field of each clean word in the coordinate of `kc` (`chord_lim`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ccc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (Sym)
open IGBlueprint.Lib.N72_7Fin.Acn
open IGBlueprint.Lib.N72_7Fin.Ccn (ct4 ca4 ct4_sym ca4_lift ca4_real near_value cw_pts cw_hw)

variable {p : ConeProfile} {h ρ τ k χ : ℝ} {w : Word}

/-- The point `-1` as the centre. -/
def mv (z : ℂ) : ℂ := -1 + z

theorem mv_ball {z : ℂ} (hz : ‖z‖ < 1/2) : ‖mv z‖ < 3/2 := by
  have := norm_add_le (-1 : ℂ) z
  rw [norm_neg, norm_one] at this
  unfold mv; linarith

theorem mv_im (z : ℂ) : (mv z).im = z.im := by simp [mv]

theorem mv_real (x : ℝ) : mv x = ((-1 + x : ℝ) : ℂ) := by simp [mv]

theorem mv_inj : Function.Injective mv := fun a b e => add_left_cancel e

theorem mv_diff : Differentiable ℂ mv := by unfold mv; fun_prop

theorem mv_deriv (z : ℂ) : HasDerivAt mv 1 z := by unfold mv; simpa using (hasDerivAt_id z).const_add (-1 : ℂ)

theorem cap_mv : MapsTo mv (points cap) (points capWin) := fun z hz => by
  rw [cap_pts] at hz
  rw [cw_pts]
  refine ⟨mem_ball_zero_iff.2 ((mv_ball ((mem_ball_zero_iff.1 hz.2).trans (by norm_num))).trans (by norm_num)), ?_⟩
  show 0 < (mv z).im
  rw [mv_im]; exact hz.1

/-- The limit along the thin tests near `-1`. -/
def CLim (h : ℝ) : Set (Fld capWin) := {F | pullAdd cap mv (fun _ => 0) F ∈ Lim h}

theorem mv_meas : Measurable (pullAdd cap mv (fun _ => 0) : Fld capWin → Fld cap) :=
  N27_1Q8.meas_pull mv_diff.differentiableOn (mv_inj.injOn) cap_mv continuousOn_const

theorem clim_meas (h : ℝ) : MeasurableSet (CLim h) := mv_meas (lim_meas h)

/-- **The constant is fixed.** -/
theorem clim_unique {F : Fld capWin} {c : ℝ} (h1 : F ∈ CLim h) (h2 : shift F c ∈ CLim h) : c = 0 := by
  have e : pullAdd cap mv (fun _ => 0) (shift F c) = shift (pullAdd cap mv (fun _ => 0) F) c :=
    N21_2.pullAdd_shift_window (U := capWin) (V := cap) mv_diff.differentiableOn mv_inj.injOn cap_mv continuousOn_const F c
  have h3 : shift (pullAdd cap mv (fun _ => 0) F) c ∈ Lim h := e ▸ (h2 : _ ∈ Lim h)
  have h4 := lim_shift h1 c
  have h5 := tendsto_nhds_unique (show Tendsto _ _ _ from h3) h4
  have h6 : h * (∫ z : ℂ, tf z) = (h + c) * ∫ z : ℂ, tf z := h5
  have := mul_right_cancel₀ tf_spec.2.ne' h6
  linarith

/-! ### The law near a boundary point -/

theorem hd_real {x : ℝ} (hx : x ∈ Ioo (-(1/2):ℝ) (1/2)) : 𝓝[halfDisk (1/2)] (x : ℂ) = 𝓝[H] (x : ℂ) := N27_1Q3.nhds_base (abs_lt.2 hx)

/-- **The limit for data which are constant near the bank.** -/
theorem bank_lim {S : Steps} (hS : S.valid) {Q : ℂ → ℂ} (hQ : Sym 4 Q) {a : ℂ → ℝ} (ha : Lift (ball 0 4) Q a) (hr : ∀ x : ℝ, |x| < 4 → a x = 0)
    (hv : ∀ x : ℝ, |x| < 2 → x < 0 → (Q x).re ∉ S.changes ∧ S.value (Q x).re = h) :
    ∀ᵐ g ∂S.law, coordField cap (Q ∘ mv) (a ∘ mv) χ g ∈ Lim h := by
  have hsub : MapsTo mv (halfDisk (1/2)) (ball 0 4) := fun z hz => mem_ball_zero_iff.2 ((mv_ball (mem_ball_zero_iff.1 hz.2)).trans (by norm_num))
  have hm := N25_6Fin.mean_spec hS
  have hlim : ∀ x ∈ Ioo (-(1/2):ℝ) (1/2), Tendsto (Q ∘ mv) (𝓝[halfDisk (1/2)] (x : ℂ)) (𝓝 (((Q (mv x)).re : ℝ) : ℂ)) ∧ Tendsto (a ∘ mv) (𝓝[halfDisk (1/2)] (x : ℂ)) (𝓝 0) := by
    intro x hx
    have h1 : |(-1 + x)| < 4 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : mv (x : ℂ) ∈ ball (0 : ℂ) 4 := by rw [mv_real, mem_ball_zero_iff, Complex.norm_real]; exact h1
    have h3 : Tendsto mv (𝓝[halfDisk (1/2)] (x : ℂ)) (𝓝 (mv x)) := mv_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h4 := (hQ.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds h2)).tendsto.comp h3
    have h5 := (ha.1.continuousAt (isOpen_ball.mem_nhds h2)).tendsto.comp h3
    have e1 : Q (mv x) = (((Q (mv x)).re : ℝ) : ℂ) := by rw [mv_real]; exact hQ.real_eq h1
    have e2 : a (mv x) = 0 := by rw [mv_real]; exact hr _ h1
    rw [e2] at h5
    rw [← e1]
    exact ⟨h4, h5⟩
  have hb : bankChart (points hWin) (1/2) (Q ∘ mv) := by
    refine ⟨by norm_num, hQ.diff.comp mv_diff.differentiableOn hsub, hQ.inj.comp mv_inj.injOn hsub, fun z hz => hQ.up _ (hsub hz) (by rw [mv_im]; exact hz.1), fun x hx L hL hLc => ?_⟩
    refine (hlim x hx).1.eventually (hLc.isClosed.isOpen_compl.mem_nhds fun hmem => ?_)
    have h0 : 0 < ((((Q (mv x)).re : ℝ) : ℂ)).im := hL hmem
    rw [Complex.ofReal_im] at h0; exact lt_irrefl _ h0
  have hτ : Lift (halfDisk (1/2)) (Q ∘ mv) (a ∘ mv) := by
    refine ⟨ha.1.comp mv_diff.continuous.continuousOn hsub, fun z hz => ?_⟩
    have h1 : HasDerivAt (Q ∘ mv) (deriv Q (mv z) * 1) z := (hQ.hasDerivAt (hsub hz)).comp z (mv_deriv z)
    rw [h1.deriv, mul_one]; exact ha.2 _ (hsub hz)
  have key := N27_1Q3.bank_ac (W := hWin) N7_1F.hWin_adm (m := S.mean) (fun z hz => hm.1 z hz) hb hτ (σ := χ) (c := h) (fun x hx => ?_) (r' := 1/4) (by norm_num) (by norm_num)
  · have h1 : ∀ᵐ F ∂(gffLaw hWin fun _ => h).map (restrictField cap), F ∈ Lim h := by
      refine (ae_map_iff (N2_3R.measurable_restrictField Abf.cap_le).aemeasurable (lim_meas h)).2 ?_
      filter_upwards [N64_1Fin.bv_const h] with g hg
      exact lim_bv (Abf.bv_mono hg (subset_univ _))
    have h2 := key.ae_le h1
    have hsc : points cap ⊆ halfDisk (1/2) := by rw [cap_pts]; exact inter_subset_inter_right _ (ball_subset_ball (by norm_num))
    have hme : Measurable (coordField cap (Q ∘ mv) (a ∘ mv) χ : HField → Fld cap) :=
      N27_1Fin.coord_meas χ (hb.2.1.mono hsc) (hb.2.2.1.mono hsc) (hb.2.2.2.1.mono_left hsc) (hτ.1.mono hsc)
    exact ae_of_ae_map hme.aemeasurable h2
  · obtain ⟨l1, l2⟩ := hlim x hx
    have h1 : |(-1 + x)| < 2 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨v1, v2⟩ := hv _ h1 (by linarith [hx.2])
    rw [← mv_real] at v1 v2
    have l3 := hm.2.2 _ (show (Q (mv x)).re ∉ (S.changes : Set ℝ) from v1)
    rw [v2] at l3
    have l4 : Tendsto (Q ∘ mv) (𝓝[halfDisk (1/2)] (x : ℂ)) (𝓝[H] (((Q (mv x)).re : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨l1, by filter_upwards [self_mem_nhdsWithin] with z hz using hb.2.2.2.1 hz⟩
    simpa using (l3.comp l4).sub (l2.const_mul χ)

/-! ### The two sides -/

theorem restr_mv (g : HField) : pullAdd cap mv (fun _ => 0) (restrictField capWin g) = pullAdd cap mv (fun _ => 0) g := by
  rw [← N27_3Fin.pullAdd_self cw_hw g]
  refine (N4_6FieldCompose.pullAdd_comp (U := hWin) (V := capWin) (W := cap) (f := fun z => z) (a := fun _ => 0) (g := mv) (b := fun _ => 0) differentiableOn_id (injOn_id _) cw_hw
    continuousOn_const mv_diff.differentiableOn mv_inj.injOn cap_mv continuousOn_const g).trans ?_
  exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp) g

/-- **The data of the corner.** -/
theorem corner_lim (k h : ℝ) : ∀ᵐ G ∂(cornerSteps k h).law, restrictField capWin G ∈ CLim h := by
  have h1 := bank_lim (S := cornerSteps k h) (h := h) (χ := 0) corner_valid Ccn.id_sym Ccn.id_lift (fun _ _ => rfl) fun x _ hx => ⟨?_, ?_⟩
  · filter_upwards [h1] with G hG
    show pullAdd cap mv (fun _ => 0) (restrictField capWin G) ∈ Lim h
    rw [restr_mv]
    have e : coordField cap ((fun z => z) ∘ mv) ((fun _ => 0) ∘ mv) 0 G = pullAdd cap mv (fun _ => 0) G := N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp) G
    rw [← e]; exact hG
  · show (x : ℂ).re ∉ ({0} : Finset ℝ)
    rw [Finset.mem_singleton]; exact hx.ne
  · show (if (x : ℂ).re < 0 then h else _) = h
    exact ite_eq_left hx

/-- The outward field `g` in the coordinate of `kc`, on `capWin`. -/
def rcw (k ρ τ : ℝ) (g : HField) : Fld capWin := coordField capWin (ct4 ρ (ct ρ τ)) (ca4 ρ (ct ρ τ)) (chi k) g

theorem cw_sub : points capWin ⊆ ball (0 : ℂ) 4 := by rw [cw_pts]; exact inter_subset_left.trans (ball_subset_ball (by norm_num))

theorem rcw_meas (h0 : 0 < ρ) (h1 : ρ < 1) (k : ℝ) : Measurable fun q : HField × ℝ => rcw k ρ q.2 q.1 := by
  have hs := fun τ => ct4_sym h0 h1 (ct_good ρ τ)
  have hl := fun τ => ca4_lift h0 h1 (ct_good ρ τ)
  have hC : Measurable fun τ : ℝ => ((ct ρ τ : ℝ) : ℂ) := Complex.measurable_ofReal.comp (ct_meas ρ)
  refine N21_2Fin.measurable_pullAdd_chartFamily (U := hWin) (V := capWin) (fun τ => ct4 ρ (ct ρ τ)) (fun τ z => -chi k * ca4 ρ (ct ρ τ) z)
    (fun τ => (hs τ).diff.mono cw_sub) (fun τ => (hs τ).inj.mono cw_sub) (fun τ z hz => (hs τ).up z (cw_sub hz) (show z ∈ ball 0 2 ∩ H from hz).2) (fun z _ => ?_)
    (fun τ => continuousOn_const.mul ((hl τ).1.mono cw_sub)) fun z _ => ?_
  · exact measurable_const.div (measurable_const.sub (hC.mul_const _))
  · refine measurable_const.mul (Measurable.add_const (measurable_const.sub (measurable_const.mul (Complex.measurable_arg.comp (measurable_const.sub (hC.mul_const _))))) _)

/-- **The chord of a clean word.** -/
theorem chord_lim (h0 : 0 < ρ) (h1 : ρ < 1) (hC : CorClean p h w ρ τ) : ∀ᵐ g ∂w.field p.K, rcw (dual p.K) ρ τ (centeredOut (dual p.K) g) ∈ CLim h := by
  have hs := ct4_sym h0 h1 hC.1
  have hl := ca4_lift h0 h1 hC.1
  have a1 := bank_lim (S := w.outerSteps p.K) (h := h) (χ := chi (dual p.K)) (N47_2Fin.outerSteps_valid _ _) hs hl (fun x hx => ca4_real h0 h1 hC.1 hx) fun x hx hx0 => by
    obtain ⟨b1, b2⟩ := near_value h0 h1 hC hx hx0.ne
    exact ⟨b1, b2.trans (ite_eq_left hx0)⟩
  rw [← N56_9Fin.out_law] at a1
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable a1] with g hg
  show pullAdd cap mv (fun _ => 0) (rcw (dual p.K) ρ τ (centeredOut (dual p.K) g)) ∈ Lim h
  have e : pullAdd cap mv (fun _ => 0) (rcw (dual p.K) ρ τ (centeredOut (dual p.K) g)) = coordField cap (ct4 ρ τ ∘ mv) (ca4 ρ τ ∘ mv) (chi (dual p.K)) (centeredOut (dual p.K) g) := by
    unfold rcw; rw [ct_eq hC.1]
    refine (N4_6FieldCompose.pullAdd_comp (U := hWin) (V := capWin) (W := cap) (hs.diff.mono cw_sub) (hs.inj.mono cw_sub) (fun z hz => hs.up z (cw_sub hz) (show z ∈ ball 0 2 ∩ H from hz).2)
      (continuousOn_const.mul (hl.1.mono cw_sub)) mv_diff.differentiableOn mv_inj.injOn cap_mv continuousOn_const _).trans ?_
    exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp) _
  rw [e]; exact hg

/-- The set of words and fields. -/
def CThn (p : ConeProfile) (h ρ : ℝ) : Set ((Word × ℝ) × HField) := {q | rcw (dual p.K) ρ q.1.2 (centeredOut (dual p.K) q.2) ∈ CLim h}

theorem wide_cthn (p : ConeProfile) (h : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) : Wide p.K (CThn p h ρ) := by
  intro μ _ _
  have a1 : Measurable fun q : (Word × ℝ) × HField => (centeredOut (dual p.K) q.2, q.1.2) := ((N56_9Fin.meas_out (dual p.K)).comp measurable_snd).prodMk measurable_fst.snd
  exact (((rcw_meas h0 h1 (dual p.K)).comp a1) (clim_meas _)).nullMeasurableSet

end IGBlueprint.Lib.N72_7Fin.Ccc
