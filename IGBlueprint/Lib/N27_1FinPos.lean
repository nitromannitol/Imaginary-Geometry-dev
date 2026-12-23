import IGBlueprint.Lib.N27_1FinAtm
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N25_6FinRed
import IGBlueprint.Lib.N25_6FinDisk

/-!
# Node 27.1: positive probability of the landing given one record

`RecLaw` collects what the kernel theorems give for the conditional law of the exit rays and the
field given a record at a fixed time. `RecLaw.pos` is the landing theorem.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N28_2Fin

local notation "V₀" => around hWin Complex.I

/-- The conditional law `κ` of the exit rays and the field given the record of `e` at time `s`.
The constant `μ` is the boundary value of the field on the bottom line. -/
structure RecLaw (k μ : ℝ) (κ : Measure (MaxPair V₀)) (n₀ : ℕ) (s : ℝ) (e : PlaneRay) : Prop where
  prob : IsProbabilityMeasure κ
  geo : ∃ T, s ≤ T ∧ e.geometricTo T
  small : e.trace s ⊆ closedBall 0 (1 / 2)
  X : e.X s ∈ Ioo 0 (2 * π)
  fine : ∀ᵐ x ∂κ, Fine V₀ x.1 ∧ (x.1 n₀).absolute s = e.absolute s ∧ s < Ray.endTime V₀ x.1 n₀
  tests : ∀ i ≥ n₀, ∀ (o : Opening) (N : Nest), o.a = e.lifted (Seed.flow k 0 0).ρ s → o.usable N →
    o.word.ready → o.unforced → MapsTo (localCoord (e.inv s) ∘ o.f) (closure (points N.outer.inside))
      (points (exhauster V₀ i)) →
    o.tested N k (κ.map fun x => o.fromExit N (Seed.flow k 0 0) s (x.1 i, x.2))
  field : ∃ g : ℂ → ℝ, Harmonic (points V₀ \ e.trace s) g ∧
    (∀ {o : Opening} {s' : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ}, Corr (e.trace s) o s' G k₀ Q δ →
      (∀ x ∈ Ioo (-δ) δ, Tendsto (fun u => g (phys (e.trace s) o (G u)) -
        e.extMean (Seed.flow k 0 0) s (phys (e.trace s) o (G u))) (𝓝[H] (x : ℂ)) (𝓝 0)) ∧
      ∀ x ∈ Ioo (s' - δ) (s' + δ), Tendsto (fun u => g (phys (e.trace s) o (G u)) - μ) (𝓝[H] (x : ℂ)) (𝓝 0)) ∧
    ∀ A : Window, points A = points V₀ \ e.trace s → κ.map (fun x => restrictField A x.2) = gffLaw A g

theorem strength_lifted {k : ℝ} (hk : 0 < k) (e : PlaneRay) (s : ℝ) :
    (e.lifted (Seed.flow k 0 0).ρ s).strength k = 2 * chi k := by
  have h1 := (flat_flow hk).s
  have h2 : (Seed.flow k 0 0).σ = chi k := rfl
  have h3 : (Seed.flow k 0 0).q = k := rfl
  rw [h2, h3] at h1
  have h4 : (e.lifted (Seed.flow k 0 0).ρ s).total = (Seed.flow k 0 0).ρ := by
    exact Fin.sum_univ_one (M := ℝ) fun _ => (Seed.flow k 0 0).ρ
  unfold CircleWord.strength
  rw [h4]
  have h5 : (2 + (Seed.flow k 0 0).ρ) / (2 * Real.sqrt k) = (1 + (Seed.flow k 0 0).ρ / 2) / Real.sqrt k := by
    have := (Real.sqrt_pos.2 hk).ne'
    field_simp
  rw [h5, h1]; ring

theorem trace_absolute (e : PlaneRay) (s : ℝ) : (e.absolute s).trace s = e.trace s := by
  show insert 0 _ = insert 0 _
  congr 1
  refine image_congr fun u hu => ?_
  show e.η (min s u) = _
  rw [min_eq_right (mem_Iic.1 hu)]

/-- **The landing has positive conditional probability** when the wall has the right winding number. -/
theorem RecLaw.pos {k : ℝ} (hk : flowing k) {d : Side} {κ : Measure (MaxPair V₀)} {n₀ : ℕ} {s : ℝ}
    {e : PlaneRay} (R : RecLaw k (d.sign * lam k) κ n₀ s e) {n : ℤ} (hn : (n : ℝ) = d.sign)
    (hW : Wall d n e (Seed.flow k 0 0).ρ s) {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) :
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
    exists_plan (k := k) (d := d) C L rfl R.small hinv hv hc hclear hr₀
  have hG₂ : G₂ '' H ⊆ H := by rw [hb₂.image_eq]; exact Rg_sub
  obtain ⟨ε, hε, hε2, hεQ⟩ := C.exists_eps hJ h0
  obtain ⟨Z, hZm, hZ, hZc⟩ := chord_event hk d hr hε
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
  have key := transfer hk0 (B := lch (w0 d k) G k₀ δ ℓ₃) (N := nst G k₀ G₂ k₂ dd) (Ob := Ob) hObH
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
      (ι := ι) (fun n => le_max_left _ _) (by rw [hinv']; exact hι) (w0_ready d k) hs hs0 ht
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
      (flat_flow hk0) (by exact hstr) (w0 d k) hObH hd1 hi1 hm1 (hG₂k _ _) x.2
    exact h3

end IGBlueprint.Lib.N27_1Fin
