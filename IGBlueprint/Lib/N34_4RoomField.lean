import IGBlueprint.Lib.N34_4DiskJoint
import IGBlueprint.Lib.N34_4RoomDefs
import IGBlueprint.Lib.N34_4_MarkedCode
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N30_2Ker

/-!
# Node 34.4, `bandReading`: the field in the chart of the marked room

The field read in the chart of the marked disk is a measurable function of the plane field and the walls, and two
rooms with the same chart and the same field in the chart carry the same plane field on their window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical Distributions
open TopologicalSpace (Opens Compacts)

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF SupercriticalConformalCovariance
open SupercriticalConformalCovariance.ZBConformal SupercriticalConformalCovariance.Reversal
open SmallGammaGeodesics.CC
open IGBlueprint.Lib.N34_3 (rightLens)

variable {Ω : Type} [MeasurableSpace Ω]

local instance (K : Compacts ℂ) : MeasurableSpace 𝓓^{⊤}_{K}(ℂ, ℝ) := borel _
local instance (K : Compacts ℂ) : BorelSpace 𝓓^{⊤}_{K}(ℂ, ℝ) := ⟨rfl⟩
local instance : BorelSpace IGBlueprint.Sph := ⟨rfl⟩

private theorem measurable_unpack_sph : Measurable IGBlueprint.unpack := by
  have hp : Continuous packed := by
    unfold packed squeeze pt
    exact OnePoint.continuous_coe.comp (by fun_prop)
  have hinj : Injective packed := IGBlueprint.Lib.N34_3.packed_injective
  have he : MeasurableEmbedding packed := hp.measurableEmbedding hinj
  have h : IGBlueprint.unpack
      = extend packed id (fun _ => Classical.epsilon fun _ : ℂ => False) := by
    funext x
    by_cases hx : ∃ z, packed z = x
    · obtain ⟨z, rfl⟩ := hx
      rw [hinj.extend_apply, IGBlueprint.Lib.N34_3.unpack_packed]
      rfl
    · rw [extend_apply' _ _ _ hx]
      unfold IGBlueprint.unpack
      congr 1
      funext z
      exact propext ⟨fun h => hx ⟨z, h⟩, False.elim⟩
  rw [h]
  exact he.measurable_extend measurable_id measurable_const

/-- The marked disk of a side whose rooms are lenses: it is a lens at the walls, it holds the mark, and the
exponential is injective on its domain. -/
theorem roomLens_good (k : ℝ) (z w : ℂ) (L R : Ω → Ray) (x : Ω) (c : Contour)
    (hg : BandRooms k z (wallData L R x) c .right) (hw : w ∈ points (c.openSide z .right)) :
    (rightLens k z w L R x).atWalls k (wallData L R x) .right ∧ w ∈ points ((rightLens k z w L R x).window z) ∧
      (rightLens k z w L R x).valid ∧
      InjOn (fun u => Complex.exp u + z) (points (rightLens k z w L R x).dom) := by
  set V := points (c.openSide z .right) with hV
  obtain ⟨l, hl, hs, hwin⟩ := hg.2.1 (connectedComponentIn V w) ⟨w, hw, rfl⟩
  have hmem : w ∈ points (l.window z) := by
    rw [hwin]
    exact mem_connectedComponentIn hw
  have hphys : w - z ∈ l.physical := by
    have h1 : w ∈ (fun x => x + z) '' l.physical := interior_subset hmem
    obtain ⟨u, hu, rfl⟩ := h1
    simpa using hu
  have hex : ∃ l : Lens, l.atWalls k (wallData L R x) .right ∧ l.scaled ∧ w - z ∈ l.physical :=
    ⟨l, hl, hs, hphys⟩
  have hspec := Classical.epsilon_spec hex
  have hat : (rightLens k z w L R x).atWalls k (wallData L R x) .right := hspec.1
  have hin : w - z ∈ (rightLens k z w L R x).physical := hspec.2.2
  have hinc := hat.1
  refine ⟨hat, ?_, hinc.1, ?_⟩
  · rw [points_window_lens]
    exact ⟨w - z, hin, by ring⟩
  · obtain ⟨y, -, hU⟩ := hinc.2.1
    refine hg.1.injOn.mono ?_
    rw [hU]
    exact connectedComponentIn_subset _ _

/-- The chart code of the marked disk is a measurable function of the walls. -/
theorem roomCode_recovers (k : ℝ) (P : Measure Ω) (z w : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) [hp : IsProbabilityMeasure P]
    (hl : ordinarySample P (.plane (period k)) k z (π / 2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π / 2) h R)
    (hg : ∀ᵐ x ∂P, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) .right)
    (J : Measure Ω) (hJP : J ≤ P) :
    Recovers J (wallData L R) (fun x => (rightLens k z w L R x).chartCode) := by
  have : IsFiniteMeasure J := isFiniteMeasure_of_le P hJP
  have hdP : AEMeasurable (wallData L R) P := markedWalls k P z h L R hk hu hp hl hr
  have hdJ : AEMeasurable (wallData L R) J := hdP.mono_measure hJP
  have hgood : ∀ᵐ x ∂J, WallLines k (wallData L R x) .right ∧
      InjOn Complex.exp ((incidentPair k (wallData L R x) .right).1.gapRegion
        (incidentPair k (wallData L R x) .right).2) := by
    refine ae_mono hJP ?_
    filter_upwards [markedLines k P z h L R hk hu hp hl hr, hg] with x h1 h2
    refine ⟨h1 .right, fun a ha b hb hab => h2.1.injOn ha hb ?_⟩
    change Complex.exp a + z = Complex.exp b + z
    rw [hab]
  have hsample : ∀ᵐ x ∂J, SampleRay (wallData L R x).1 ∧ SampleRay (wallData L R x).2 :=
    ae_mono hJP (walls_sample k P z h L R (lt_trans two_pos hk) hu hp hl hr)
  obtain ⟨β, hβ, hβa⟩ :=
    markedSelect k (lt_trans two_pos hk) hu .right (w - z) J (wallData L R) hdJ hsample hgood
  exact ⟨hdJ, β, hβ, hβa.mono fun x hx => hx.symm⟩

/-- **The field in the chart of the marked disk is measurable.** -/
theorem aemeasurable_room_unsigned (k : ℝ) (hk : 2 < k) (hu4 : k < 4) (P : Measure Ω) [IsProbabilityMeasure P]
    (z w : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hl : ordinarySample P (.plane (period k)) k z (π / 2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π / 2) h R)
    (hg : ∀ᵐ x ∂P, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) .right)
    (J : Measure Ω) (hJP : J ≤ P)
    (hwJ : ∀ᵐ x ∂J, w ∈ points ((ordinaryContour k (h x)).openSide z .right)) :
    AEMeasurable (fun x => (rightLens k z w L R x).unsigned k z (wallSection k L h x)) J := by
  have hfl : flowing k := ⟨lt_trans two_pos hk, hu4⟩
  set u : Ω → PlaneField := wallSection k L h with hudef
  have huJ : AEMeasurable u J :=
    (aemeasurable_wallSection k (π / 2) P z h L hfl hl).mono_measure hJP
  set F : Ω → Walls := wallData L R with hFdef
  have hgood : ∀ᵐ x ∂J, (rightLens k z w L R x).valid ∧
      InjOn (fun u => Complex.exp u + z) (points (rightLens k z w L R x).dom) := by
    filter_upwards [hwJ, ae_mono hJP hg] with x h1 h2
    exact (roomLens_good k z w L R x _ h2 h1).2.2
  obtain ⟨hF, f, hf, hae⟩ := roomCode_recovers k P z w h L R hk hu4 hl hr hg J hJP
  set δ : Walls → Window := fun d => (f d).1 with hδdef
  set Φ : Walls → ℂ → ℂ := fun d y => unpack ((f d).2.1 (pt y)) with hΦdef
  set a : Walls → ℝ := fun d => (f d).2.2 with hadef
  have hδ : Measurable δ := measurable_fst.comp hf
  have ha : Measurable a := measurable_snd.comp (measurable_snd.comp hf)
  have hΦ : ∀ y, Measurable fun d => Φ d y := fun y =>
    measurable_unpack_sph.comp
      ((measurable_pi_apply (pt y)).comp (measurable_fst.comp (measurable_snd.comp hf)))
  have hcode : ∀ᵐ x ∂J, δ (F x) = (rightLens k z w L R x).dom ∧
      EqOn (Φ (F x)) (rightLens k z w L R x).liftMap (closure H \ {0}) ∧
      a (F x) = (rightLens k z w L R x).argument Complex.I := by
    filter_upwards [hae] with x hx
    refine ⟨congrArg Prod.fst hx, fun y hy => ?_, congrArg (fun c => c.2.2) hx⟩
    have hpt : pt y ∈ closure half :=
      image_closure_subset_closure_image OnePoint.continuous_coe ⟨y, hy.1, rfl⟩
    have h2 := congrArg (fun c => c.2.1 (pt y)) hx
    have h3 : (f (F x)).2.1 (pt y) = (rightLens k z w L R x).chart (pt y) :=
      h2.trans (if_pos hpt)
    show unpack ((f (F x)).2.1 (pt y)) = unpack ((rightLens k z w L R x).chart (pt y))
    rw [h3]
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset ℕ)
  set K : ℕ → Compacts ℂ := fun n =>
    ⟨IGBlueprint.Lib.N2_3.kSet (e n), IGBlueprint.Lib.N2_3.isCompact_kSet (e n)⟩ with hKdef
  set E : HTest → ℕ → Set Walls := fun φ n => pushSet Φ δ z φ (K n) with hEdef
  have hE : ∀ φ n, MeasurableSet (E φ n) := fun φ n =>
    measurableSet_pushSet Φ δ z φ hΦ hδ (K n)
  choose τ hτm hτ using fun (φ : HTest) (n : ℕ) => exists_pushTau Φ z φ hΦ (K n)
  have hcov : ∀ φ, ∀ᵐ x ∂J, ∃ n, F x ∈ E φ n := by
    intro φ
    filter_upwards [hgood, hcode] with x h1 h2
    obtain ⟨s, hs'⟩ := exists_pushSet Φ δ z φ h1.1 h1.2 h2.2.1 h2.1
    obtain ⟨n, hn⟩ := he s
    subst hn
    exact ⟨n, hs'⟩
  have hread : ∀ φ n, ∀ᵐ x ∂J, F x ∈ E φ n → ∀ T : PlaneField,
      (rightLens k z w L R x).unsigned k z T φ
        = T (planeTest (K n) (τ φ n (F x))) + driftRead Φ a k φ (F x) := by
    intro φ n
    filter_upwards [hgood, hcode] with x h1 h2 hx T
    rw [lens_unsigned_apply h1.1 k z h1.2 T φ, driftRead_eq h1.1 h2.2.1 h2.2.2 k φ,
      pushSet_read Φ z φ h1.1 h1.2 h2.2.1 (K n) hx.1 (τ φ n (F x)) (hτ φ n (F x))]
  have htot : ∀ (φ : HTest) (d : Walls), ∃ n, d ∈ E φ n ∨ ((∀ m, d ∉ E φ m) ∧ n = 0) := by
    intro φ d
    by_cases h : ∃ n, d ∈ E φ n
    · exact h.imp fun n hn => Or.inl hn
    · exact ⟨0, Or.inr ⟨fun m hm => h ⟨m, hm⟩, rfl⟩⟩
  set Ξ : HTest → PlaneField × Walls → ℝ := fun φ q =>
    q.1 (planeTest (K (Nat.find (htot φ q.2))) (τ φ (Nat.find (htot φ q.2)) q.2))
      + driftRead Φ a k φ q.2 with hΞdef
  have hΞ : ∀ φ, Measurable (Ξ φ) := by
    intro φ
    exact Measurable.find
      (f := fun n (q : PlaneField × Walls) =>
        q.1 (planeTest (K n) (τ φ n q.2)) + driftRead Φ a k φ q.2)
      (p := fun n (q : PlaneField × Walls) => q.2 ∈ E φ n ∨ ((∀ m, q.2 ∉ E φ m) ∧ n = 0))
      (fun n => (measurable_eval_planeTest (K n) (fun q : PlaneField × Walls => q.1)
          measurable_fst (fun q => τ φ n q.2) ((hτm φ n).comp measurable_snd)).add
        ((measurable_driftRead Φ a hΦ ha k φ).comp measurable_snd))
      (fun n => by
        have h1 : MeasurableSet {d : Walls | d ∈ E φ n ∨ ((∀ m, d ∉ E φ m) ∧ n = 0)} := by
          have h2 : MeasurableSet {d : Walls | ∀ m, d ∉ E φ m} := by
            rw [setOf_forall]
            exact MeasurableSet.iInter fun m => (hE φ m).compl
          exact (hE φ n).union (h2.inter (MeasurableSet.const (n = 0)))
        exact measurable_snd h1)
      (fun q => htot φ q.2)
  have hΞread : ∀ φ, ∀ᵐ x ∂J, ∀ T : PlaneField,
      Ξ φ (T, F x) = (rightLens k z w L R x).unsigned k z T φ := by
    intro φ
    filter_upwards [hcov φ, ae_all_iff.2 (hread φ)] with x h1 h2 T
    have hmem : F x ∈ E φ (Nat.find (htot φ (F x))) := by
      rcases Nat.find_spec (htot φ (F x)) with h | ⟨hno, -⟩
      · exact h
      · exact absurd h1 (not_exists.2 hno)
    exact (h2 _ hmem T).symm
  obtain ⟨N, hN, hNae⟩ := exists_field_factor J (fun x => (u x, F x))
    (fun x => (rightLens k z w L R x).unsigned k z (u x))
    (fun φ => ⟨Ξ φ, hΞ φ, (hΞread φ).mono fun x hx => (hx _).symm⟩)
  exact (hN.comp_aemeasurable (huJ.prodMk hF)).congr hNae

/-- **Same chart and same field in the chart: the plane fields agree on the window.** -/
theorem lens_same_field {l l' : Lens} (hv : l.valid) (hv' : l'.valid) (k : ℝ) (z : ℂ)
    (hi : InjOn (fun u => Complex.exp u + z) (points l.dom))
    (hi' : InjOn (fun u => Complex.exp u + z) (points l'.dom))
    (hc : l.chartCode = l'.chartCode) (T T' : PlaneField) (hun : l.unsigned k z T = l'.unsigned k z T') :
    restrictField (l.window z) T' = restrictField (l.window z) T := by
  have hdom : l.dom = l'.dom := congrArg Prod.fst hc
  have hchart : ∀ x ∈ closure half, l.chart x = l'.chart x := fun x hx => by
    have := congrFun (congrArg (fun c => c.2.1) hc) x
    simpa [Lens.chartCode, hx] using this
  have harg : l.argument Complex.I = l'.argument Complex.I := congrArg (fun c => c.2.2) hc
  have hlift : EqOn l.liftMap l'.liftMap (closure H) := fun y hy => by
    have hpt : pt y ∈ closure half :=
      image_closure_subset_closure_image OnePoint.continuous_coe ⟨y, hy, rfl⟩
    exact congrArg unpack (hchart _ hpt)
  have hwin : l'.window z = l.window z := by
    unfold Lens.window Lens.physical
    rw [hdom]
  set f : ℂ → ℂ := fun ζ => l.project ζ + z with hfdef
  set f' : ℂ → ℂ := fun ζ => l'.project ζ + z with hf'def
  have hf : IsConformalBijection f (points hWin) (points (l.window z)) := lens_conformal hv z hi
  have hf' : IsConformalBijection f' (points hWin) (points (l'.window z)) := lens_conformal hv' z hi'
  have hff : EqOn f f' (points hWin) := fun y hy => by
    have h1 := hlift (subset_closure hy)
    show Complex.exp (l.liftMap y) + z = Complex.exp (l'.liftMap y) + z
    rw [h1]
  have hH : IsOpen (points hWin) := hWin.isOpen
  -- the drift
  have hdrift : ∀ φ : HTest, ∫ x, lensDrift l k x * φ x = ∫ x, lensDrift l' k x * φ x := fun φ => by
    have h1 := driftRead_eq (Φ := fun (_ : Unit) y => l.liftMap y) (a := fun _ => l.argument Complex.I)
      (d := ()) hv (fun _ _ => rfl) rfl k φ
    have h2 := driftRead_eq (Φ := fun (_ : Unit) y => l.liftMap y) (a := fun _ => l.argument Complex.I)
      (d := ()) hv' (fun y hy => hlift hy.1) harg k φ
    exact h1.symm.trans h2
  have hpush : ∀ φ : HTest, T (asTest ⊤ (confPushTest hf φ)) = T' (asTest ⊤ (confPushTest hf φ)) := by
    intro φ
    have heq : ∀ y, confPushTest hf' φ y = confPushTest hf φ y := by
      refine push_unique hf φ (confPushTest hf' φ) ?_ fun ζ hζ => ?_
      · rw [hf.2.image_eq, ← hwin]
        exact (confPushTest hf' φ).tsupport_subset
      · have hd : deriv f ζ = deriv f' ζ :=
          Filter.EventuallyEq.deriv_eq (hff.eventuallyEq_of_mem (hH.mem_nhds hζ))
        rw [hff hζ, hd]
        exact confPush_forward hf' φ hζ
    have has : asTest ⊤ (confPushTest hf' φ) = asTest ⊤ (confPushTest hf φ) := by
      ext y
      rw [IGBlueprint.Lib.N2_3.coe_asTest _ (subset_univ _ : tsupport (confPushTest hf' φ) ⊆ points ⊤),
        IGBlueprint.Lib.N2_3.coe_asTest _ (subset_univ _ : tsupport (confPushTest hf φ) ⊆ points ⊤)]
      exact heq y
    have h1 := congrArg (fun g : HField => g φ) hun
    try beta_reduce at h1
    rw [lens_unsigned_apply hv k z hi T φ, lens_unsigned_apply hv' k z hi' T' φ, hdrift φ] at h1
    have h2 := add_right_cancel h1
    change T (asTest ⊤ (confPushTest hf φ)) = T' (asTest ⊤ (confPushTest hf' φ)) at h2
    rwa [has] at h2
  refine DFunLike.ext _ _ fun ψ => ?_
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply (le_top : l.window z ≤ ⊤) T' ψ,
    IGBlueprint.Lib.N2_3R.restrictField_apply (le_top : l.window z ≤ ⊤) T ψ]
  set g : ℂ → ℂ := invFunOn f (points hWin) with hgdef
  have hg : IsConformalBijection g (points (l.window z)) (points hWin) :=
    InteractingSLE.isConformalBijection_invFunOn hH hf
  set φ : HTest := confPushTest hg ψ with hφ
  have hψ : ∀ y, ψ y = confPushTest hf φ y := by
    refine push_unique hf φ ψ (by rw [hf.2.image_eq]; exact ψ.tsupport_subset) fun ζ hζ => ?_
    have hw : f ζ ∈ points (l.window z) := hf.2.mapsTo hζ
    have hgf : g (f ζ) = ζ := hf.2.injOn.leftInvOn_invFunOn hζ
    have h1 := confPush_forward hg ψ hw
    rw [hgf, ← hφ] at h1
    have hch : deriv g (f ζ) * deriv f ζ = 1 := by
      have hdg : DifferentiableAt ℂ g (f ζ) := hg.1.differentiableAt ((l.window z).isOpen.mem_nhds hw)
      have hdf : DifferentiableAt ℂ f ζ := hf.1.differentiableAt (hH.mem_nhds hζ)
      rw [← deriv_comp ζ hdg hdf]
      have : (g ∘ f) =ᶠ[𝓝 ζ] id :=
        Filter.eventually_of_mem (hH.mem_nhds hζ) fun y hy => hf.2.injOn.leftInvOn_invFunOn hy
      rw [this.deriv_eq, deriv_id]
    have hn : ‖deriv g (f ζ)‖ ^ 2 * ‖deriv f ζ‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, hch, norm_one, one_pow]
    calc ψ (f ζ) * ‖deriv f ζ‖ ^ 2 = φ ζ * ‖deriv g (f ζ)‖ ^ 2 * ‖deriv f ζ‖ ^ 2 := by rw [h1]
      _ = φ ζ := by rw [mul_assoc, hn, mul_one]
  have has : asTest ⊤ ψ = asTest ⊤ (confPushTest hf φ) := by
    ext y
    rw [IGBlueprint.Lib.N2_3.coe_asTest _ (subset_univ _ : tsupport ψ ⊆ points ⊤),
      IGBlueprint.Lib.N2_3.coe_asTest _ (subset_univ _ : tsupport (confPushTest hf φ) ⊆ points ⊤)]
    exact hψ y
  rw [has]
  exact (hpush φ).symm

/-- Restriction to a window commutes with adding a constant. -/
theorem restrictField_shift (W : Window) (T : PlaneField) (c : ℝ) :
    restrictField W (shift T c) = shift (restrictField W T) c := by
  refine DFunLike.ext _ _ fun ψ => ?_
  have h1 : ((asTest ⊤ ψ : Test (⊤ : Window)) : ℂ → ℝ) = ψ :=
    IGBlueprint.Lib.N2_3.coe_asTest _ (subset_univ _ : tsupport ψ ⊆ points ⊤)
  rw [IGBlueprint.Lib.N2_3R.restrictField_apply (le_top : W ≤ ⊤) (shift T c) ψ,
    IGBlueprint.Lib.N30_2Ker.shift_apply, IGBlueprint.Lib.N30_2Ker.shift_apply,
    IGBlueprint.Lib.N2_3R.restrictField_apply (le_top : W ≤ ⊤) T ψ, h1]

end IGBlueprint.Lib.N34_4
