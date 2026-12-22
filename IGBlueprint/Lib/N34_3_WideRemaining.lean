import IGBlueprint.S34CellsData
import IGBlueprint.S32WallsData
import IGBlueprint.S28Graph
import IGBlueprint.Lib.N34_3_Parameters
import IGBlueprint.Lib.N34_3_Future
import IGBlueprint.Lib.N34_3_PlaneShift
import IGBlueprint.Lib.N29_1Dyadic
import IGBlueprint.Lib.N29_1Sampling
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N29_2AlignedSequence
import IGBlueprint.Lib.N28_3RestartAlignment
import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.Lib.N21_2NormalizeRestart

/-! Node 34.3, `wideRemaining`: every tail of the right side of the wide room is connected.

The part of the plane reached only after time `t` is the complement of the curve up to time `t`.
It is the union, over dense marks first reached after `t`, of the same regions at those marks,
and these are connected because the wide room holds at every mark. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### The deterministic part -/

theorem isProperMap_of_proper {c : Contour} (hc : c.proper) : IsProperMap c.η := by
  have htop : Tendsto c.η atTop (Bornology.cobounded ℂ) := N24_5.tendsto_cobounded_of_pt hc.2.2
  have hbot : Tendsto (fun t => c.η (-t)) atTop (Bornology.cobounded ℂ) :=
    N24_5.tendsto_cobounded_of_pt (hc.2.1.comp tendsto_neg_atTop_atBot)
  have hbot' : Tendsto c.η atBot (Bornology.cobounded ℂ) := by
    have h := hbot.comp tendsto_neg_atBot_atTop
    refine h.congr fun t => ?_
    simp [Function.comp]
  refine isProperMap_iff_tendsto_cocompact.2 ⟨hc.1, ?_⟩
  rw [← Metric.cobounded_eq_cocompact (α := ℂ), cocompact_eq_atBot_atTop]
  exact hbot'.sup htop

theorem volume_past_inter_future {c : Contour} (hc : c.atArea) (t : ℝ) :
    volume (c.η '' Iic t ∩ c.η '' Ici t) = 0 := by
  have hsub : c.η '' Iic t ∩ c.η '' Ici t ⊆
      ⋃ n : ℕ, c.interval (t - n) t ∩ c.interval t (t + n) := by
    rintro p ⟨⟨u, hu, hup⟩, ⟨v, hv, hvp⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (max (t - u) (v - t))
    refine mem_iUnion.2 ⟨n, ⟨u, ⟨?_, hu⟩, hup⟩, ⟨v, ⟨hv, ?_⟩, hvp⟩⟩
    · linarith [le_max_left (t - u) (v - t)]
    · linarith [le_max_right (t - u) (v - t)]
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact volume_past_future hc (by linarith) (by linarith)

/-- A piece of the curve with positive length lies in no null set. -/
theorem not_interval_subset {c : Contour} (hc : c.atArea) {a b : ℝ} (hab : a < b) {N : Set ℂ}
    (hN : volume N = 0) : ¬ c.interval a b ⊆ N := by
  intro h
  have h0 := measure_mono_null h hN
  rw [hc.2.2 a b hab.le, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- The interior of the future after `s` is the complement of the past up to `s`. -/
theorem interior_future {c : Contour} (hc : c.atArea) (s : ℝ) :
    interior (c.η '' Ici s) = (c.η '' Iic s)ᶜ := by
  have hp := isProperMap_of_proper hc.1
  refine subset_antisymm ?_ (interior_maximal ?_ (hp.isClosedMap _ isClosed_Iic).isOpen_compl)
  · rintro p hpV ⟨u, hu, rfl⟩
    have hO : IsOpen (c.η ⁻¹' interior (c.η '' Ici s)) := isOpen_interior.preimage hc.1.1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO u hpV
    refine not_interval_subset hc (a := u - ε / 2) (b := u - ε / 4) (by linarith)
      (volume_past_inter_future hc s) ?_
    rintro q ⟨v, hv, rfl⟩
    have hu' : u ≤ s := hu
    refine ⟨⟨v, ?_, rfl⟩, interior_subset (hball ?_)⟩
    · show v ≤ s
      linarith [hv.2]
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hv.1, hv.2]
  · intro p hp'
    obtain ⟨v, rfl⟩ := hc.2.1 p
    have hsv : s < v := not_le.1 fun hv => hp' ⟨v, hv, rfl⟩
    exact ⟨v, hsv.le, rfl⟩

theorem connected_beyond {c : Contour} (hc : c.atArea) {D : Set ℂ} (hD : Dense D)
    (hmark : ∀ w ∈ D, c.atMark w)
    (hconn : ∀ w ∈ D, IsPreconnected (interior (c.η '' Ici (c.through w)))) (t : ℝ) :
    IsConnected (c.η '' Iic t)ᶜ := by
  have hp := isProperMap_of_proper hc.1
  have hpast (s : ℝ) : IsClosed (c.η '' Iic s) := hp.isClosedMap _ isClosed_Iic
  have hfut (s : ℝ) : IsClosed (c.η '' Ici s) := hp.isClosedMap _ isClosed_Ici
  have hval (w : ℂ) (hw : w ∈ D) : c.η (c.through w) = w := by
    have h : c.through w ∈ c.η ⁻¹' {w} := by
      rw [show c.η ⁻¹' {w} = {c.through w} from hmark w hw]
      exact rfl
    exact h
  have hlate (w : ℂ) (hw : w ∈ D) (h : w ∉ c.η '' Iic t) : t < c.through w :=
    not_le.1 fun hle => h ⟨c.through w, hle, hval w hw⟩
  set S : Set (Set ℂ) := (fun w => interior (c.η '' Ici (c.through w))) ''
    {w | w ∈ D ∧ t < c.through w} with hS
  have hUsub : ⋃₀ S ⊆ (c.η '' Iic t)ᶜ := by
    refine sUnion_subset ?_
    rintro _ ⟨w, ⟨_, hw⟩, rfl⟩
    simp only [interior_future hc]
    exact compl_subset_compl.2 (image_mono (Iic_subset_Iic.2 hw.le))
  have hU : IsPreconnected (⋃₀ S) := by
    refine IsPreconnected.sUnion_directed ?_ ?_
    · rintro _ ⟨w1, h1, rfl⟩ _ ⟨w2, h2, rfl⟩
      have key (a b : ℂ) (hab : c.through a ≤ c.through b) :
          interior (c.η '' Ici (c.through b)) ⊆ interior (c.η '' Ici (c.through a)) :=
        interior_mono (image_mono (Ici_subset_Ici.2 hab))
      rcases le_total (c.through w1) (c.through w2) with h | h
      · exact ⟨_, ⟨w1, h1, rfl⟩, subset_rfl, key _ _ h⟩
      · exact ⟨_, ⟨w2, h2, rfl⟩, key _ _ h, subset_rfl⟩
    · rintro _ ⟨w, ⟨hw, _⟩, rfl⟩
      exact hconn w hw
  have hdense : (c.η '' Iic t)ᶜ ∩ D ⊆ ⋃₀ S := by
    rintro w ⟨hwt, hwD⟩
    set s := c.through w with hs
    have hts : t < s := hlate w hwD hwt
    have hopen : IsOpen ((c.η '' Iic t ∪ c.η '' Ici s)ᶜ) := ((hpast t).union (hfut s)).isOpen_compl
    have hne : ((c.η '' Iic t ∪ c.η '' Ici s)ᶜ).Nonempty := by
      have h := not_interval_subset hc hts
        (N := c.η '' Iic t ∩ c.η '' Ici t ∪ c.η '' Iic s ∩ c.η '' Ici s)
        (measure_union_null (volume_past_inter_future hc t) (volume_past_inter_future hc s))
      obtain ⟨q, ⟨v, hv, rfl⟩, hq⟩ := not_subset.1 h
      refine ⟨c.η v, fun h' => hq ?_⟩
      rcases h' with h' | h'
      · exact Or.inl ⟨h', ⟨v, hv.1, rfl⟩⟩
      · exact Or.inr ⟨⟨v, hv.2, rfl⟩, h'⟩
    obtain ⟨w', hw'U, hw'D⟩ := hD.inter_open_nonempty _ hopen hne
    have hv := hval w' hw'D
    have htv : t < c.through w' :=
      hlate w' hw'D fun h => hw'U (Or.inl h)
    have hvs : c.through w' < s :=
      not_le.1 fun hle => hw'U (Or.inr ⟨c.through w', hle, hv⟩)
    refine ⟨_, ⟨w', ⟨hw'D, htv⟩, rfl⟩, ?_⟩
    simp only [interior_future hc]
    rintro ⟨u, hu, huw⟩
    have h1 : u ∈ c.η ⁻¹' {w} := huw
    rw [show c.η ⁻¹' {w} = {c.through w} from hmark w hwD] at h1
    have h2 : u = s := h1
    have h3 : u ≤ c.through w' := hu
    linarith
  have hopen : IsOpen ((c.η '' Iic t)ᶜ) := (hpast t).isOpen_compl
  have hcl : (c.η '' Iic t)ᶜ ⊆ closure (⋃₀ S) :=
    (hD.open_subset_closure_inter hopen).trans (closure_mono hdense)
  have hne : ((c.η '' Iic t)ᶜ).Nonempty := by
    have h := not_interval_subset hc (show t < t + 1 by linarith)
      (volume_past_inter_future hc t)
    obtain ⟨q, ⟨v, hv, rfl⟩, hq⟩ := not_subset.1 h
    exact ⟨c.η v, fun h' => hq ⟨h', ⟨v, hv.1, rfl⟩⟩⟩
  have hUne : (⋃₀ S).Nonempty := by
    obtain ⟨w, hwU, hwD⟩ := hD.inter_open_nonempty _ hopen hne
    exact ⟨w, hdense ⟨hwU, hwD⟩⟩
  exact IsConnected.subset_closure ⟨hUne, hU⟩ hUsub hcl

theorem openSide_right {c : Contour} (hc : c.proper) (w : ℂ) :
    points (c.openSide w .right) = interior (c.η '' Ici (c.through w)) := by
  have hset : (c.side w .right).finiteTrace = c.η '' Ici (c.through w) := by
    ext q
    show pt q ∈ (c.side w .right).trace ↔ _
    rw [side_trace hc]
    constructor
    · intro h
      rcases sideRun_right c w h with h | ⟨p, hp, hpq⟩
      · exact absurd h (OnePoint.coe_ne_infty q)
      · have : p = q := OnePoint.coe_injective hpq
        exact this ▸ hp
    · rintro ⟨u, hu, rfl⟩
      exact mem_sideRun_right c w hu
  show interior (c.side w .right).finiteTrace = _
  rw [hset]

/-! ### Samples at other marks -/

/-- A sample of the flow from one mark gives a sample from every mark and angle, on the same
probability space and from the same field. -/
theorem exists_sample (h28_3 : type_of% @IGBlueprint.n28_3) (k : ℝ) (P : Measure Ω) (z : ℂ)
    (h : Ω → PlaneField) (L : Ω → Ray) (θ0 : ℝ) (hk : 0 < k) (hu : k < 4)
    [IsProbabilityMeasure P]
    (hl : ordinarySample P (.plane (period k)) k z θ0 h L) (w : ℂ) (θ : ℝ) :
    ∃ L' : Ω → Ray, ordinarySample P (.plane (period k)) k w θ h L' := by
  have hflow : flowing k := ⟨hk, hu⟩
  have hs0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have hc : chi k = 2 / Real.sqrt k - Real.sqrt k / 2 := rfl
  have hl' : lam k = π / Real.sqrt k := rfl
  have hfrac : 2 / Real.sqrt k - Real.sqrt k / 2 = (4 - k) / (2 * Real.sqrt k) := by
    field_simp
    rw [Real.sq_sqrt hk.le]
    ring
  have hchi : 0 < chi k := by
    rw [hc, hfrac]
    exact div_pos (by linarith) (by positivity)
  have hgood : (Seed.flow k 0 0).good := PlaneTurn.flow_good hflow
  have hper : (Seed.flow k 0 0).r = period k := by
    show (2 - k + fullTurn * 0 / lam k + 2) * lam k = 2 * π * chi k
    rw [hl', hc, hfrac]
    field_simp
    ring
  have hkey : ∀ p : Seed, p = Seed.flow k 0 0 → p.good → p.r = period k → p.q < 4 →
      (∃ F, PlaneVersion p F) →
      ∃ L' : Ω → Ray, ordinarySample P (.plane (period k)) k w θ h L' := by
    intro p hpdef hp hpr hq4 hF
    obtain ⟨F, hF⟩ := hF
    have hr : 0 < p.r := N21_2.seed_r_pos hp
    have hlaw : HasLawOn P h (Background.plane p.r).law := by
      rw [hpr]
      exact hl.2.1
    have hbg : (Background.plane p.r).law = (wpField p.r).map (fun x => x.rep) :=
      N28_3.plane_background_law hp
    have hrep : Measurable (fun x : WPField p.r => x.rep) := N21_2.measurable_rep hr
    have hred : Measurable (reduceField (U := ⊤) p.r) := N21_2.measurable_reduce _
    have hY0 : P.map (fun x => reduceField p.r (h x)) = wpField p.r := by
      have h1 : (P.map h).map (reduceField p.r) = P.map (fun x => reduceField p.r (h x)) :=
        AEMeasurable.map_map_of_aemeasurable hred.aemeasurable hlaw.1
      have h2 : P.map h = (wpField p.r).map (fun x => x.rep) := hlaw.2.trans hbg
      have h3 : ((wpField p.r).map (fun x => x.rep)).map (reduceField p.r) = wpField p.r := by
        rw [Measure.map_map hred hrep]
        conv_rhs => rw [← Measure.map_id (μ := wpField p.r)]
        congr 1
        funext x
        exact N21_2.reduce_rep hr x
      exact h1.symm.trans ((congrArg (Measure.map (reduceField p.r)) h2).trans h3)
    set h' : Ω → PlaneField := hlaw.1.mk h with hh'
    have hh : h =ᵐ[P] h' := hlaw.1.ae_eq_mk
    have hm' : Measurable h' := hlaw.1.measurable_mk
    set c : ℝ := θ * p.σ with hcdef
    set H : Ω → PlaneField := fun x => moveField ⊤ w c (h' x) with hHdef
    have hH : Measurable H := by
      refine (N25_1.measurable_moveField w c fun v _ => ?_).comp hm'
      show v + w ∈ ((⊤ : Window) : Set ℂ)
      rw [N24_5.coe_top_window]
      exact mem_univ _
    set Y : Ω → WPField p.r := fun x => reduceField p.r (H x) with hYdef
    have hY : Measurable Y := hred.comp hH
    have hint : ∀ (g : PlaneField) (j : ℤ),
        reduceField p.r (shift g ((j : ℝ) * p.r)) = reduceField p.r g := by
      intro g j
      refine (N21_2.reduce_eq_iff.2 ?_).symm
      exact ⟨j, rfl⟩
    have hYlaw : P.map Y = wpField p.r := by
      set Y0 : Ω → WPField p.r := fun x => reduceField p.r (h x) with hY0def
      have hY0m : AEMeasurable Y0 P := hred.comp_aemeasurable hlaw.1
      set Φ : WPField p.r → WPField p.r :=
        fun q => reduceField p.r (shift (moveField ⊤ w 0 q.rep) c) with hΦdef
      have hΦ : Measurable Φ := by
        refine hred.comp ((show Measurable (fun g : PlaneField => shift g c) from
          N21_2.measurable_shift_eval.comp (measurable_const.prodMk measurable_id)).comp
          ((N25_1.measurable_moveField w 0 fun v _ => ?_).comp hrep))
        show v + w ∈ ((⊤ : Window) : Set ℂ)
        rw [N24_5.coe_top_window]
        exact mem_univ _
      have hae : Y =ᵐ[P] Φ ∘ Y0 := by
        filter_upwards [hh] with x hx
        obtain ⟨j, hj⟩ : fieldCongr p.r (h x) (Y0 x).rep :=
          N21_2.reduce_eq_iff.1 (N21_2.rep_spec hr (Y0 x)).1.symm
        have hcommute : moveField ⊤ w 0 (shift (h x) ((j : ℝ) * p.r)) =
            shift (moveField ⊤ w 0 (h x)) ((j : ℝ) * p.r) := by
          refine N25_2Pin.fld_ext fun φ => ?_
          rw [moveField_zero_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply,
            moveField_zero_apply, mass_tpush]
        have hmove : moveField ⊤ w c (h x) = shift (moveField ⊤ w 0 (h x)) c := by
          have h0 := PlaneTurn.moveField_add w 0 c (h x)
          rwa [zero_add] at h0
        show reduceField p.r (moveField ⊤ w c (h' x)) =
          reduceField p.r (shift (moveField ⊤ w 0 (Y0 x).rep) c)
        rw [← hx, hj, hcommute, hmove, N25_2Pin.shift_shift,
          add_comm ((j : ℝ) * p.r) c, ← N25_2Pin.shift_shift, hint]
      rw [Measure.map_congr hae, ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hY0m,
        hY0, map_reduce_shift_move hp w c]
    set e : Ω → PlaneRay := fun x => F (Y x) with hedef
    have he : Measurable e := hF.1.comp hY
    have hpair : HasLawOn P (fun x => (e x, Y x)) (entrance p) := by
      have hm : Measurable fun y : WPField p.r => (F y, y) := hF.1.prodMk measurable_id
      refine ⟨(he.prodMk hY).aemeasurable, ?_⟩
      rw [N29_1.entrance_eq_map hp hF, ← hYlaw, Measure.map_map hm hY]
      rfl
    have hgen : ∀ᵐ x ∂P, (e x).generated ∧ Continuous (e x).X := by
      have h1 : ∀ᵐ y ∂wpField p.r, (F y).generated ∧ Continuous (F y).X :=
        N29_1.ae_planeVersion_of_property hp hF (Q := fun e => e.generated ∧ Continuous e.X)
          ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => ⟨he.1, he.2.1⟩)
      rw [← hYlaw] at h1
      exact ae_of_ae_map (p := fun y : WPField p.r => (F y).generated ∧ Continuous (F y).X)
        hY.aemeasurable h1
    obtain ⟨γ, hγ, hγseq⟩ := N29_2.exists_measurable_alignedSequence hp e H he hH hgen
    have halign : ∀ᵐ x ∂P, ∃ j : ℤ, ((e x).addIndex j).aligned p (Y x).rep := by
      have h1 := N28_3.ae_entrance_aligned hp
      rw [← hpair.2] at h1
      exact ae_of_ae_map
        (p := fun y : PlaneRay × WPField p.r => ∃ j : ℤ, (y.1.addIndex j).aligned p y.2.rep)
        hpair.1 h1
    have hclause : ∀ᵐ x ∂P, ∃ i : ℤ, ((e x).addIndex i).aligned p (H x) ∧
        γ x = ((e x).addIndex i).sequence := by
      filter_upwards [halign, hgen, hγseq] with x hx hg hs
      obtain ⟨j, hj⟩ := hx
      obtain ⟨m, hm⟩ : fieldCongr p.r (Y x).rep (H x) :=
        N21_2.reduce_eq_iff.1 (N21_2.rep_spec hr (Y x)).1
      have hchart : reciprocalDisk ((e x).trace 0) 0 ((e x).inv 0) :=
        (N24_5Ray.atTip_of_generated hg.1 0).1
      have hi := N29_1.aligned_add_int hchart hj m
      rw [← hm] at hi
      exact ⟨_, hi, hs _ hi⟩
    refine ⟨γ, ?_, hl.2.1, ?_⟩
    · exact hl.1
    rw [← hpdef]
    refine ⟨?_, hγ.aemeasurable, ?_⟩
    · show w ∈ points (⊤ : Window)
      show w ∈ ((⊤ : Window) : Set ℂ)
      rw [N24_5.coe_top_window]
      exact mem_univ _
    have hHae : ∀ᵐ x ∂P, moveField ⊤ w c (h x) = H x := by
      filter_upwards [hh] with x hx
      show _ = moveField ⊤ w c (h' x)
      rw [← hx]
    simp only [show (Background.plane (period k)).U = ⊤ from rfl, ite_true]
    refine ⟨e, ⟨?_, ?_⟩, ?_⟩
    · refine hpair.1.congr ?_
      filter_upwards [hHae] with x hx
      show (e x, Y x) = (e x, reduceField p.r (moveField ⊤ w c (h x)))
      rw [hx]
    · refine (Measure.map_congr ?_).trans hpair.2
      filter_upwards [hHae] with x hx
      show (e x, reduceField p.r (moveField ⊤ w c (h x))) = (e x, Y x)
      rw [hx]
    · filter_upwards [hclause, hHae] with x hx hHx
      change ∃ i : ℤ, ((e x).addIndex i).aligned p (moveField ⊤ w c (h x)) ∧
        γ x = ((e x).addIndex i).sequence
      rw [hHx]
      exact hx
  refine hkey _ rfl hgood hper hu ?_
  exact (h28_3 k 0 0 hflow (by linarith)).2.2.2.1

/-! ### The piece -/

theorem wideRemaining (h28_3 : type_of% @IGBlueprint.n28_3)
    (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hroom : ∀ (w : ℂ) (L' R' : Ω → Ray),
      ordinarySample P (.plane (period k)) k w (π/2) h L' →
      ordinarySample P (.plane (period k)) k w (-π/2) h R' →
      ∀ᵐ x ∂P, WideRoom k w (wallData L' R' x) (ordinaryContour k (h x))) :
    ∀ᵐ x ∂P, let c := ordinaryContour k (h x)
      ∀ t : ℝ, c.through z < t →
        IsConnected (onSphere (c.openSide z .right) \ (pt '' c.interval (c.through z) t)) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℂ
  haveI : Countable D := hDc.to_subtype
  have hmarks : ∀ᵐ x ∂P, ∀ w : D,
      (ordinaryContour k (h x)).atMark w ∧
      IsConnected (onSphere ((ordinaryContour k (h x)).openSide w .right)) := by
    refine ae_all_iff.2 fun w => ?_
    obtain ⟨L', hL'⟩ := exists_sample h28_3 k P z h L (π/2) hk (by linarith) hl w (π/2)
    obtain ⟨R', hR'⟩ := exists_sample h28_3 k P z h L (π/2) hk (by linarith) hl w (-π/2)
    filter_upwards [hroom w L' R' hL' hR'] with x hx
    exact ⟨hx.2.1, hx.2.2.1⟩
  have harea := hroom z L R hl hr
  filter_upwards [hmarks, harea] with x hx hz
  intro c t ht
  have hc : c.atArea := hz.1
  have hconn : ∀ w ∈ D, IsPreconnected (interior (c.η '' Ici (c.through w))) := by
    intro w hw
    have h1 := (hx ⟨w, hw⟩).2.isPreconnected
    rw [← openSide_right hc.1 w]
    exact (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 h1
  have hmain := connected_beyond hc hD (fun w hw => (hx ⟨w, hw⟩).1) hconn t
  have hset : points (c.openSide z .right) \ c.interval (c.through z) t = (c.η '' Iic t)ᶜ := by
    rw [openSide_right hc.1, interior_future hc]
    have hsplit : c.η '' Iic t = c.η '' Iic (c.through z) ∪ c.interval (c.through z) t := by
      show _ = _ ∪ c.η '' Icc (c.through z) t
      rw [← image_union, Iic_union_Icc_eq_Iic ht.le]
    rw [hsplit, compl_union]
    rfl
  have himage : onSphere (c.openSide z .right) \ (pt '' c.interval (c.through z) t) =
      pt '' (c.η '' Iic t)ᶜ := by
    rw [← hset, image_diff (show Function.Injective pt from OnePoint.coe_injective)]
    rfl
  rw [himage]
  exact hmain.image pt OnePoint.continuous_coe.continuousOn

end IGBlueprint.Lib.N34_3
