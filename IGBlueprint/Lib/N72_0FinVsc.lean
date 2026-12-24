import IGBlueprint.Lib.N72_0FinVsb
import IGBlueprint.Lib.N40_4FinOrd
import IGBlueprint.Lib.N40_2RepLocB
import IGBlueprint.Lib.N27_5FinConF

/-!
# Node 72.0: the lines of the plane near the source

`deck_ref`: when `k * r` is added to the field, the line from zero moves by the deck `k`. `plane_line`: for almost every field of the plane and
all `k`, the line read near zero from the field raised by `k * r` is, near the source, the copy `k` of the ray of the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Vis

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N72_0Fin.Cov (Twist cor)
open IGBlueprint.Lib.N27_3K8 (Ob)

variable {p : Seed} {V O : Window} {θ : ℝ}

/-- The line read near zero. -/
def LSet (c : Fld O → RayPath) (V : Window) (φ : Fld O) : Set ℂ := (rayDecode (c φ)).tipLog '' Iic ((rayDecode (c φ)).exitTime V)

theorem tw_id (k : ℤ) : Twist (points dWin) (fun z => z) (fun _ => -(fullTurn * k)) (fun _ => ((fullTurn * k : ℝ) : ℂ) * Complex.I) := by
  refine ⟨differentiableOn_const _, fun z _ => ?_, by simp⟩
  have : Complex.exp (((fullTurn * k : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show ((fullTurn * k : ℝ) : ℂ) * Complex.I = k * (2 * π * Complex.I) by unfold fullTurn; push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [this, mul_one]

theorem ch_id (k : ℤ) : Ch (points dWin) (points dWin) (fun z => z) (fun z => z) (fun _ => -(fullTurn * k)) := by
  have hs : SC (points dWin) := ⟨id, by rw [pD]; exact ⟨differentiableOn_id, bijOn_id _⟩⟩
  refine ⟨hs, hs, by rw [pD]; exact Metric.mem_ball_self one_pos, rfl, differentiableOn_id, bijOn_id _, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, continuousOn_const,
    fun z _ => ?_⟩
  have h1 := N21_2Fin.argOf_exp_im_copy (((-(fullTurn * k) : ℝ) : ℂ) * Complex.I)
  have h2 : Complex.exp (((-(fullTurn * k) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show ((-(fullTurn * k) : ℝ) : ℂ) * Complex.I = ((-k : ℤ) : ℂ) * (2 * π * Complex.I) by unfold fullTurn; push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-k)
  rw [h2, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h1
  rw [deriv_id'']; exact h1

theorem cor_id (k : ℤ) (w : ℂ) : cor p (fun _ => -(fullTurn * k)) (fun _ => ((fullTurn * k : ℝ) : ℂ) * Complex.I) (fun z => z) w = -(k * p.r) := by
  have h : p.A = p.r / fullTurn - p.σ := rfl
  have hf : fullTurn ≠ 0 := by unfold fullTurn; positivity
  unfold cor
  rw [h, Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.I_re, Complex.I_im]
  field_simp; ring

theorem deck_ref (hp : p.good) (hq : flowing p.q) (hO : Ob (.proper dWin 0) 0 V O) {c : Fld O → RayPath} (hc : Reads p θ V O c)
    (hO' : ∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V O) :
    ∀ᵐ φ ∂(gffLaw dWin 0).map (restrictField O), ∀ k : ℤ,
      On (deck k) (rayDecode (c φ)).tipLog (rayDecode (c (shift φ (k * p.r)))).tipLog ((rayDecode (c φ)).exitTime V)
        ((rayDecode (c (shift φ (k * p.r)))).exitTime V) := by
  have hU : properData dWin 0 := N26_4Fin.disk_data
  have := LQGMetric.standardBorelSpace_distOn dWin
  have := LQGMetric.standardBorelSpace_distOn O
  have hP : IsProbabilityMeasure (gffLaw dWin 0) := N25_2.isProbabilityMeasure_gffLaw hU.1.2 (N24_3Fin.harm_loc hU.2.2.2.2)
  refine AeFactor.ae_map_of_ae (Ω := Fld dWin) (C := Fld O) (P := gffLaw dWin 0) (N25_2.measurable_restrictField hO.le) (ae_all_iff.2 fun k => ?_)
  filter_upwards [mov_fixed hp hq θ (ch_id k) hU (tw_id k) hO (hO' _) hc hc] with φ h1
  have h2 : fldI dWin (fun z => z) (cor p (fun _ => -(fullTurn * k)) (fun _ => ((fullTurn * k : ℝ) : ℂ) * Complex.I) (fun z => z)) 1 φ = shift φ (k * p.r) := by
    have h3 := N27_5Fin.add_regular (U := dWin) (O := dWin) le_rfl (g := fun _ => (k : ℝ) * p.r) continuousOn_const φ
    rw [N28_2Fin.restrict_self] at h3
    refine Eq.trans ?_ h3.symm
    show pullAdd dWin (fun z => z) (fun w => -1 * cor p _ _ _ w) φ = _
    congr 1; funext w; rw [cor_id]; ring
  rw [h2] at h1
  have h4 := N29_12Fin.restrict_shift (U := dWin) hO.le φ ((k : ℝ) * p.r)
  rw [h4] at h1
  obtain ⟨t₀, h5, h6⟩ := h1
  refine ⟨t₀, h5, fun t ht => ?_⟩
  obtain ⟨s, hs, e⟩ := h6 t ht
  exact ⟨s, hs, e.trans (by unfold deck fullTurn; push_cast; ring)⟩

theorem li_deck (k : ℤ) : Li (deck k) := by
  have hre : ∀ v : ℂ, (deck k v).re = v.re := fun v => by simp [deck, fullTurn]
  refine ⟨⟨by unfold deck; fun_prop, fun M => ⟨M, fun v hv => by rwa [hre]⟩⟩, fun v _ w _ e => add_right_cancel e, fun R => ⟨R, fun v _ hv => by rwa [hre] at hv⟩⟩

theorem Li_same_range {L : ℝ → ℂ} (hL : N29_1.ProperLine L) (T : ℝ) : Same (L '' Iic T) (range L) := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hL.hi.eventually (eventually_gt_atTop 0))
  have h1 : Same (L '' Iic (max S T)) (range L) := ⟨0, fun v hv => ⟨fun ⟨s, _, e⟩ => ⟨s, e⟩, fun ⟨s, e⟩ => ⟨s, (by
    by_contra h2
    have h3 : 0 < (L s).re := hS s ((le_max_left _ _).trans (not_le.1 h2).le)
    rw [e] at h3; linarith), e⟩⟩⟩
  exact (Lin.cut ⟨hL.cont.continuousOn, hL.inj.injOn, hL.lo⟩ (le_max_right S T)).trans h1

/-- The ray of an angle from zero is a sample over the plane. -/
theorem origin_sample {K : ℝ} (hp : p.sector K) (θ : ℝ) :
    RaySample (.plane p.r) p (wpField p.r) 0 θ (fun x => (x.rep : PlaneField)) fun x => (originRay p θ x.rep).sequence := by
  classical
  have hg := hp.2.2.1
  have hq4 : p.q < 4 := N40_2Rep.sector_q_lt hp
  have hr := N21_2.seed_r_pos hg
  obtain ⟨o1, o2⟩ := N40_2Rep.originRay_spec hg hq4 θ
  have hF := N40_2Rep.planeVersion_spec hg hq4
  have hm : ∀ x : WPField p.r, moveField ⊤ 0 (θ * p.σ) (x.rep : PlaneField) = shift x.rep (θ * p.σ) := fun x => by
    rw [N29_12Fin.move_zero le_top, N28_2Fin.restrict_self]
  have hRm := N29_1.measurable_modField_raise hr (θ * p.σ)
  have hm2 : Measurable fun y : WPField p.r => (planeVersion p y, y) := hF.1.prodMk measurable_id
  have e : (fun x : WPField p.r => (planeVersion p (x.raise (θ * p.σ)), reduceField p.r (moveField ⊤ 0 (θ * p.σ) (x.rep : PlaneField)))) =
      (fun y => (planeVersion p y, y)) ∘ fun x => x.raise (θ * p.σ) := funext fun x => by
    show _ = (planeVersion p (x.raise _), x.raise _); rw [hm]; rfl
  have key : ∃ e : WPField p.r → PlaneRay, HasLawOn (wpField p.r) (fun x => (e x, reduceField p.r (moveField ⊤ 0 (θ * p.σ) (x.rep : PlaneField)))) (entrance p) ∧
      ∀ᵐ x ∂wpField p.r, ∃ i : ℤ, ((e x).addIndex i).aligned p (moveField ⊤ 0 (θ * p.σ) (x.rep : PlaneField)) ∧
        (originRay p θ x.rep).sequence = ((e x).addIndex i).sequence := by
    refine ⟨fun x => planeVersion p (x.raise (θ * p.σ)), ⟨?_, ?_⟩, ?_⟩
    · rw [e]; exact (hm2.comp hRm).aemeasurable
    · rw [e, ← Measure.map_map hm2 hRm, N29_1.wpField_map_raise hg, ← N29_2Closed.entrance_eq_map hg hF]
    · filter_upwards [o2] with x hx
      rw [hm]
      exact ⟨_, hx, rfl⟩
  refine ⟨mem_univ _, ?_, ?_⟩
  · refine aemeasurable_pi_iff.2 fun n => ((measurable_cutRay (W := exhauster ⊤ n)).comp_aemeasurable o1).congr ?_
    have h1 := (entLaws_of N27_3K8.h21 hg).full
    rw [N29_2Closed.entrance_eq_map hg hF] at h1
    have h2 := ae_of_ae_map hm2.aemeasurable h1
    rw [← N29_1.wpField_map_raise hg (θ * p.σ)] at h2
    filter_upwards [ae_of_ae_map hRm.aemeasurable h2] with x hx
    refine cutRay_eq (e := originRay p θ x.rep) ?_
    exact N26_1Fin.good_addIndex hx.st.1 _
  · exact (ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)).mpr key

/-- **The lines of the plane.** -/
theorem plane_line {K : ℝ} (hp : p.sector K) (hO : Ob (.proper dWin 0) 0 V O) (hO' : ∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V O)
    (hO₂ : Ob (.plane p.r) 0 V O) (hV : closure (points V) ⊆ Metric.ball 0 1) {c : Fld O → RayPath} (hc : Reads p θ V O c) (hl : ∀ φ, Ln p V (rayDecode (c φ))) :
    ∀ᵐ x ∂wpField p.r, ∀ k : ℤ, Same (LSet c V (restrictField O (shift x.rep (k * p.r)))) (deck k '' range (originRay p θ x.rep).tipLog) := by
  have hg := hp.2.2.1
  have hq4 : p.q < 4 := N40_2Rep.sector_q_lt hp
  have hq : flowing p.q := ⟨hg.1, hq4⟩
  have hr := N21_2.seed_r_pos hg
  have hP : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField hr).1
  have hfit := N29_8Prop.planeFits hg
  have hlaw : HasLawOn (wpField p.r) (fun x => (x.rep : PlaneField)) (Background.plane p.r).law := ⟨(N21_2.measurable_rep hr).aemeasurable, (N30_3FinSh.plane_law hr).symm⟩
  have hs := origin_sample hp θ
  have hac := loc_ac hg hq θ hO hfit hlaw hs hO₂
  have hd := ae_of_ae_map ((N25_2.measurable_restrictField le_top).comp (N21_2.measurable_rep hr)).aemeasurable (hac.ae_le (deck_ref hg hq hO hc hO'))
  filter_upwards [hd, read_line hg hc hfit hlaw hs hO₂, N40_4Fin.ae_fine_origin hp θ] with x x1 x2 x3 k
  have h0 : restrictField O (shift x.rep (k * p.r)) = shift (restrictField O x.rep) (k * p.r) := N29_12Fin.restrict_shift le_top _ _
  set L := rayDecode (c (restrictField O x.rep)) with hL
  have hLn : Ln p V L := hl _
  have h1 : L.tipLog '' Iic (L.exitTime V) = (originRay p θ x.rep).tipLog '' Iic (L.exitTime V) := by
    refine image_congr fun t ht => ?_
    refine ((x2 t ht).2).symm.trans ?_
    have h2 := N29_1.logPath_sequence x3.log.toTipProps 0 t
    rw [N25_1Fin.addIndex_zero'] at h2
    rw [show around (Background.plane p.r).U 0 = ⊤ from N25_6Fin.around_zero ⊤, h2]; simp [deck]
  have hpos : ∀ s ≤ L.exitTime V, (L.tipLog s).re < 0 := fun s hs => hLn.neg hO.zero hV hs
  rw [h0]
  refine (on_same (li_deck k) hLn.lin hpos (hl _).lin (x1 k)).trans ?_
  have h2 : Same (L.tipLog '' Iic (L.exitTime V)) (range (originRay p θ x.rep).tipLog) := h1 ▸ Li_same_range x3.line _
  obtain ⟨R, hR⟩ := h2
  refine ⟨R, fun v hv => ?_⟩
  have hre : ∀ v : ℂ, (deck k v).re = v.re := fun v => by simp [deck, fullTurn]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, (hR w (by rwa [hre] at hv)).1 hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, (hR w (by rwa [hre] at hv)).2 hw, rfl⟩

end IGBlueprint.Lib.N72_0Fin.Vis
