import IGBlueprint.Lib.N43_6FinWall
import IGBlueprint.Lib.N27_1FinRdF

/-!
# Node 43.6: positive probability of the landing given one record

`rec_pos`: `RecLaw.pos` of 27.1 for a wall of any height in the landing window. `lands_not_null`: under the maximal law the
landing event is not a null event. `trialStep`: the step `TrialStep`. The event `Lands` of 27.1 reads the ray only, so its
measurability and the passage from the corridor to the landing are used as they are.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N43_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N22_1Fin (StdAe Good)
open IGBlueprint.Lib.N27_1Fin hiding corridor_comp chord_event lands_not_null

local notation "V₀" => around hWin Complex.I

/-- **The landing has positive conditional probability** when the wall has the right winding number. -/
theorem rec_pos {k ρ : ℝ} (hk : flowing k) (hρ : ρ ∈ Ioo (crit k) (avoid k)) {d : Side} {κ : Measure (MaxPair V₀)} {n₀ : ℕ} {s : ℝ}
    {e : PlaneRay} (R : RecLaw k (wallH k d ρ) κ n₀ s e) {n : ℤ} (hn : (n : ℝ) = d.sign)
    (hW : N27_1Fin.Wall d n e (Seed.flow k 0 0).ρ s) {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) :
    κ {x | Lands k d J x.1} ≠ 0 := by
  have hk0 : 0 < k := hk.1
  obtain ⟨T, hsT, hg⟩ := R.geo
  obtain ⟨o, G, k₀, Q, δ, ℓ₁, ℓ₂, ℓ₃, c, hoa, hv, hunf, hc, hclear, C, L, hw⟩ := hW
  rw [hn] at hw
  have hrdy : o.word.ready := hclear.ready (N24_1Fin.word_ordered o C.hz hv.2.2.2.1 hv.1.1) hc
  have how : o.a.w = -e.U s := by rw [hoa]; rfl
  obtain ⟨g, hgh, hgb, hgl⟩ := R.field
  have hopen : IsOpen (points V₀ \ e.trace s) := (V₀).isOpen.sdiff (hull_trace hg hsT).comp.isClosed
  let A : Window := ⟨points V₀ \ e.trace s, hopen⟩
  have hA : points A = points V₀ \ e.trace s := rfl
  have hAV : A ≤ V₀ := sdiff_subset
  obtain ⟨r₀, hr₀, hcomp⟩ := corridor_comp hk hg hsT points_V₀ adm_V₀ d (flat_flow hk0) rfl C L how R.X hw hA
    (by rw [hA]; exact hgh) (hgb C).1 (hgb C).2
  have hinv : ∀ ζ, localCoord (e.inv s) ζ = F (e.trace s) ζ := fun ζ => by
    show N21_3.chart (e.inv s) _ = N21_3.chart (mapOf (e.trace s)) _
    rw [mapOf_trace hg hsT]
  obtain ⟨r, G₂, k₂, δ₂, dd, hr, hrr, hb₂, Rg', hxv, hus, hval, hmat, hmaps⟩ :=
    exists_plan (k := ρ + 4) (d := d) C L rfl R.small hinv hv hc hclear hr₀
  have hG₂ : G₂ '' H ⊆ H := by rw [hb₂.image_eq]; exact Rg_sub
  obtain ⟨ε, hε, hε2, hεQ⟩ := C.exists_eps hJ h0
  obtain ⟨Z, hZm, hZ, hZc⟩ := chord_event hk hρ d hr hε
  -- the windows of the caps
  choose ι₀ hι₀ using hmaps
  let ι : ℕ → ℕ := fun n => max n₀ (ι₀ n)
  have hmono := N22_1Fin.exhausts_mono exh_V₀
  have hι : ∀ n, MapsTo (localCoord (e.inv s) ∘ o.f)
      (closure (points (nst G k₀ G₂ k₂ dd n).outer.inside)) (points (exhauster V₀ (ι n))) := fun n p hp =>
    hmono (le_max_right _ _) (hι₀ n hp)
  -- the field along the corridor
  let Ob : Window := win (Rg d.sign r)
  have hOb : points Ob = Rg d.sign r := points_win_Rg _ _
  have hObH : points Ob ⊆ H := by rw [hOb]; exact Rg_sub
  have hd1 : DifferentiableOn ℂ (fun u => phys (e.trace s) o (G u)) (points Ob) := C.phys_diff.mono hObH
  have hi1 : InjOn (fun u => phys (e.trace s) o (G u)) (points Ob) := C.phys_inj.mono hObH
  have hmA : MapsTo (fun u => phys (e.trace s) o (G u)) (points Ob) (points A) := fun u hu => by
    rw [hA]; exact C.phys_maps points_V₀ (hObH hu)
  have hm1 : MapsTo (fun u => phys (e.trace s) o (G u)) (points Ob) (points V₀) := hmA.mono_right hAV
  have hac : ContinuousOn (fun z => -chi k * aC (e.trace s) ℓ₁ ℓ₂ ℓ₃ z) (points Ob) :=
    continuousOn_const.mul ((C.aC_lift L).1.mono hObH)
  let X : MaxPair V₀ → Fld Ob := fun x =>
    coordField Ob (fun u => phys (e.trace s) o (G u)) (aC (e.trace s) ℓ₁ ℓ₂ ℓ₃) (chi k) x.2
  have hXm : Measurable X := (N25_6Fin.measurable_pull hd1 hi1 hm1 hac).comp measurable_snd
  have hXe : ∀ x, X x = coordField Ob (fun u => phys (e.trace s) o (G u)) (aC (e.trace s) ℓ₁ ℓ₂ ℓ₃) (chi k)
      (restrictField A x.2) := fun x => (N25_6Fin.pullAdd_restr hd1 hi1 hmA hAV hac x.2).symm
  have hXl : κ.map X = (gffLaw A g).map (coordField Ob (fun u => phys (e.trace s) o (G u))
      (aC (e.trace s) ℓ₁ ℓ₂ ℓ₃) (chi k)) := by
    rw [← hgl A hA]
    refine (congrArg (fun f => κ.map f) (funext hXe)).trans ?_
    exact (Measure.map_map (N25_6Fin.measurable_pull hd1 hi1 hmA hac)
      ((N2_3R.measurable_restrictField hAV).comp measurable_snd)).symm
  have hG₂k : ∀ (a b : ℝ), G₂ '' kcap a b ⊆ points Ob := fun a b => by
    rw [hOb, ← hb₂.image_eq]; exact image_mono fun v hv => hv.1
  have hdd := Rg'.d0
  have hstr : o.a.strength k = 2 * chi k := by rw [hoa]; exact strength_lifted hk0 e s
  -- the transfer
  have key := transfer hk0 (B := lch (w0 d (ρ + 4)) G k₀ δ ℓ₃) (N := nst G k₀ G₂ k₂ dd) (Ob := Ob) hObH
    (fun n => (hus n).2.1) hval (fun n q hq => ?_) (κ := κ) (X := X) hXm.aemeasurable
    (E := fun n x => o.toEdge (nst G k₀ G₂ k₂ dd n) ((x.1 (ι n)).inward s)) (fun n => ?_)
    (by rw [hXl]; exact (hcomp r hr hrr).2) (Z := Z) hZ hZm.nullMeasurableSet
  · refine fun hnull => key ?_
    have hfin := R.fine
    refine measure_mono_null_ae ?_ hnull
    filter_upwards [hfin] with x hx
    rintro ⟨q, hq, he⟩
    obtain ⟨hs, hs0, t, ht, x', hx', hrun, hin⟩ := hZc q hq
    obtain ⟨h1, h2, h3⟩ := hεQ x' hx'
    have hE := hx.2.1
    have htr := trace_absolute e s
    have hinv' : (e.absolute s).inv s = e.inv s := by unfold PlaneRay.inv; rw [htr]
    have hU' : (e.absolute s).U s = e.U s := by show e.U (min s s) = _; rw [min_self]
    refine landed_of_curve (E := e.absolute s) (n₀ := n₀) (τ := s) hx.1 hE (by rw [htr]; exact C) L (by rw [htr]; exact hw)
      (by rw [hU']; exact how) (by rw [htr]; exact R.small) hx.2.2 (by rw [htr]; exact Rg') hG₂ hxv
      (ι := ι) (fun n => le_max_left _ _) (by rw [hinv']; exact hι) (w0_ready d (ρ + 4)) hs hs0 ht
      ((hx'.le).trans hε2) h1 h2 h3 hrun (by rw [hb₂.image_eq]; exact hin) fun n => (he n).symm
  · obtain ⟨v, hv1, h1, rfl⟩ := outer_points C Rg'.h₂ Rg'.hm (by positivity) hdd Rg'.dδ
      (N4_1.middle_subset_outer (hus n).2.1 hq)
    show back G k₀ δ _ ∈ _
    rw [C.chart.back_hat (Or.inl h1)]
    exact hG₂k _ _ ⟨v, hv1, rfl⟩
  · obtain ⟨heq, Gn, hGm, hGe, -, hGb⟩ := R.tests (ι n) (le_max_left _ _) o (nst G k₀ G₂ k₂ dd n) hoa (hus n) hrdy hunf (hι n)
    refine ⟨Gn, hGm, ?_, hGb _ (hval n) (hmat n k)⟩
    have hmeas : AEMeasurable (fun x : MaxPair V₀ => o.fromExit (nst G k₀ G₂ k₂ dd n) (Seed.flow k 0 0) s (x.1 (ι n), x.2)) κ := by
      by_contra hcon
      have := R.prob
      simp only [Measure.map_of_not_aemeasurable_of_ne_zero hcon (IsProbabilityMeasure.ne_zero κ)] at heq
      exact experiment_no_atom hk0 (hus n).2.1
        hrdy _ heq.2
    have h1 := ae_of_ae_map hmeas hGe
    filter_upwards [h1, R.fine] with x hx hf
    refine hx.symm.trans (congrArg Gn ?_)
    obtain ⟨T', hT', hg'⟩ : ∃ T', s ≤ T' ∧ (x.1 (ι n)).geometricTo T' :=
      ⟨_, hf.2.2.le.trans (hf.1.walks.past (le_max_left _ _)).1, hf.1.walks.geo (ι n)⟩
    have htr : (x.1 (ι n)).trace s = e.trace s := by
      rw [← trace_past hf.1.walks (le_max_left n₀ (ι₀ n)) hf.2.2.le]
      have h2 : ((x.1 n₀).absolute s).trace s = (e.absolute s).trace s := by rw [hf.2.1]
      rwa [trace_absolute, trace_absolute] at h2
    have h3 := field_id C L Rg'.h₂ le_rfl Rg'.hm (a := (n : ℝ) + 1) (by positivity) hdd Rg'.dδ hg' hT' htr
      (flat_flow hk0) (by exact hstr) (w0 d (ρ + 4)) hObH hd1 hi1 hm1 (hG₂k _ _) x.2
    exact h3

/-- **The landing event is not a null event**, for every height in the landing window. -/
theorem lands_not_null {k ρ : ℝ} (hk : flowing k) (hρ : ρ ∈ Ioo (crit k) (avoid k)) (d : Side) {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) :
    maximal (Seed.flow k 0 0) V₀ (fun _ => wallH k d ρ) {x | Lands k d J x.1} ≠ 0 := by
  intro hnull
  have hp := good_flow hk
  have hU := prop_V₀ (wallH k d ρ)
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hU
  obtain ⟨n₀, hn₀⟩ := exists_level₀
  obtain ⟨hPp, hPi, hfine, κ, hκ, hg, hR⟩ := rec_law (μ := wallH k d ρ) hk hn₀
  set P := maximal (Seed.flow k 0 0) V₀ fun _ => wallH k d ρ with hP
  have h1 := ae_of_ae_map hg.mF (N25_6Fin.fibre' hg (q := fun x => ¬ Lands k d J x.1) (by rw [ae_iff]; simpa using hnull))
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) = d.sign := by
    rcases sign_cases d with h | h
    · exact ⟨1, by rw [h]; norm_num⟩
    · exact ⟨-1, by rw [h]; norm_num⟩
  have h2 : ∀ᵐ x ∂P, ¬ N27_1Fin.Wall d n (pr n₀ x).1 (Seed.flow k 0 0).ρ t₀ := by
    filter_upwards [h1, hR] with x a1 a2 hW
    refine rec_pos hk hρ a2 hn hW hJ h0 ?_
    rw [ae_iff] at a1
    simpa using a1
  have hstd : StdAe P := N26_1Fin.stdAe_max (hfine.mono fun x hx => hx.2)
  have hstd' : StdAe (P.map (pr n₀)) := by
    rw [hPi]; exact N22_1Fin.stdAe_pair (N22_1Fin.ae_good (hE.pres _ (hE.ex.1 n₀).1))
  have h3 := N22_1Fin.ae_map_of_ae' (measurable_pr n₀) hstd hstd' (p := fun y => ¬ N27_1Fin.Wall d n y.1 (Seed.flow k 0 0).ρ t₀) h2
  rw [hPi] at h3
  refine wall_pos hU (hE.ex.1 n₀).1 hp (d := d) (s := t₀) ?_ n h3
  obtain ⟨hL, -⟩ := level_law (μ := wallH k d ρ) hk (hE.ex.1 n₀).1 hn₀
  filter_upwards [hL] with x hx
  obtain ⟨⟨T, hT, hgeo⟩, -, hsm, hX⟩ := hx
  exact exists_wall hgeo hT.le hp.2 hsm hX d

/-- **A first landing has positive probability**, at every height in the landing window. -/
theorem trialStep : TrialStep := by
  intro k ρ d hk hρ
  have := N27_1Q12.polish_rayStd
  obtain ⟨n₀, hn₀⟩ := exists_level₀
  obtain ⟨hprob, -, hfine, -⟩ := rec_law (μ := wallH k d ρ) hk hn₀
  set P := maximal (.flow k 0 0) V₀ (fun _ => wallH k d ρ) with hP
  have hfst : Measurable (Prod.fst : MaxPair V₀ → Ray) := measurable_fst
  have hstd : StdAe (P.map Prod.fst) :=
    stdAe_nice ((ae_map_iff hfst.aemeasurable N27_1Q12.measurableSet_good).2 (hfine.mono fun x hx => hx.2))
  have hn : ∀ᵐ g ∂P.map Prod.fst, Nice V₀ g :=
    N22_1Fin.ae_map_of_ae' hfst (N26_1Fin.stdAe_max (hfine.mono fun x hx => hx.2)) hstd
      (hfine.mono fun x hx => ⟨hx.1, hx.2⟩)
  obtain ⟨S, hSm, hSc, hSl, -, hS0⟩ := N27_1Q12.exists_codes hn k d
  refine ⟨S, hSc.analyticSet, hSl, pos_iff_ne_zero.2 fun h0 => ?_⟩
  refine lands_not_null hk hρ d isOpen_univ (mem_univ 0) (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [hfine, ae_of_ae_map hfst.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hS0),
    measure_eq_zero_iff_ae_notMem.1 h0] with x h1 h2 h3 h4
  exact h2 ⟨⟨h1.1, h4⟩, h3⟩

end IGBlueprint.Lib.N43_6Fin
