import IGBlueprint.Lib.N62_8FinStBnk
import IGBlueprint.Lib.N62_8FinStDet
import IGBlueprint.Lib.PrintedP8eThin
import IGBlueprint.Lib.PrintedP8eSide

/-!
# The field of a stopped line has the flow line heights on its banks

At one sample: the field of the line stopped late is compared with the fields of the line stopped at
the rational times before. Unzipped at such a time the earlier field has the heights of the later
word on the line, and the difference of the two fields vanishes on the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N4_1Parts
  IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N4_1Diff IGBlueprint.Lib.N59_2Fin
  IGBlueprint.Lib.N62_8Fin InteractingSLE QuantumZipper

variable {k : ℝ} {w : Word} {a : Stage} {σ0 : ℝ≥0∞} {v : ℂ → ℝ} {T : ℝ≥0}
  {c : Passage} {σs : Side} {m r : ℝ} {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {ρ : ℝ → ℝ}
  {τ : ℝ → ℝ≥0}

/-- What is used of the field of the line stopped at the time `T`. -/
def TimeData (k : ℝ) (w : Word) (a : Stage) (σ0 : ℝ≥0∞) (v : ℂ → ℝ) (T : ℝ≥0) : Prop :=
  ∃ (MT : HField) (vT : ℂ → ℝ), Harmonic (offLine a T) vT ∧ Represents MT (offLine a T) vT ∧
    Represents MT (QuantumZipper.H \ fwdHull a.toDrive.realDriver T) (activeMean k w a T) ∧
    ∀ q ρ : ℚ, 0 < (ρ : ℝ) → ∀ f : ℂ → ℂ,
      (∀ z : ℂ, 0 < z.im → f z = fwdMapInv a.toDrive.realDriver T ((q : ℝ) + (ρ : ℝ) * z)) →
      MapsTo f (halfDisk 1) (offLine a σ0) → ∀ u ∈ Ioo (0 : ℝ) 1,
      oddAcross u (fun z => v (f z) - vT (f z))

theorem marks_fin (w : Word) : w.marks.Finite := by
  unfold Word.marks InteractingSLE.forceJumpSet
  exact Set.toFinite _

theorem off_hull_sub (h : Reg w a) (hl : 0 < a.life) (htl : (T : ℝ≥0∞) ≤ a.life) :
    QuantumZipper.H \ fwdHull a.toDrive.realDriver T ⊆ offLine a T := by
  rw [offLine_coe h]
  exact off_hull_off_line h hl htl

/-- The points of an open interval which are not sent to a mark. -/
theorem exists_unmarked {G : ℂ → ℂ} {s t u v : ℝ} (hG : StrictMonoOn (fun x : ℝ => (G x).re) (Ioo s t))
    (hsu : s ≤ u) (hvt : v ≤ t) (huv : u < v) (w : Word) :
    ∃ x ∈ Ioo u v, (G x).re ∉ w.marks := by
  have hf : {x : ℝ | x ∈ Ioo u v ∧ (G x).re ∈ w.marks}.Finite := by
    refine Finite.of_finite_image (f := fun x : ℝ => (G x).re) ((marks_fin w).subset ?_)
      (hG.injOn.mono (show {x : ℝ | x ∈ Ioo u v ∧ (G x).re ∈ w.marks} ⊆ Ioo s t from
        fun x hx => ⟨hsu.trans_lt hx.1.1, hx.1.2.trans_le hvt⟩))
    rintro _ ⟨x, hx, rfl⟩; exact hx.2
  obtain ⟨x, hx, hxf⟩ := ((Ioo_infinite huv).sdiff hf).nonempty
  exact ⟨x, hx, fun h => hxf ⟨hx, h⟩⟩

/-- **The field of the line stopped at `T`, near the diameter of a side chart.** -/
theorem collar_limits (h : Reg w a) (hl : 0 < a.life) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ a.life)
    (C : SideChart c σs m r Φ L α ρ)
    (hD : MapsTo Φ (halfDisk r) (QuantumZipper.H \ fwdHull a.toDrive.realDriver T))
    (hreal : ∀ x ∈ Ioo (-r) r, Φ x ∉ QuantumZipper.H \ fwdHull a.toDrive.realDriver T)
    (hm : MapsTo Φ (halfDisk r) (offLine a σ0)) {MT : HField} {vT : ℂ → ℝ}
    (hvT : Harmonic (offLine a T) vT) (hvTr : Represents MT (offLine a T) vT)
    (hMT : Represents MT (QuantumZipper.H \ fwdHull a.toDrive.realDriver T) (activeMean k w a T))
    (hodd : ∀ q ρ : ℚ, 0 < (ρ : ℝ) → ∀ f : ℂ → ℂ,
      (∀ z : ℂ, 0 < z.im → f z = fwdMapInv a.toDrive.realDriver T ((q : ℝ) + (ρ : ℝ) * z)) →
      MapsTo f (halfDisk 1) (offLine a σ0) → ∀ u ∈ Ioo (0 : ℝ) 1,
      oddAcross u (fun z => v (f z) - vT (f z)))
    {p : ℝ} (hp : p ∈ Ioo (-r) r) :
    ∃ δ > 0, ∃ G : ℂ → ℂ, ∃ e : ℝ, ball (p : ℂ) δ ⊆ ball 0 r ∧
      StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (p - δ) (p + δ)) ∧
      ContinuousOn (fun x : ℝ => (G x).re) (Ioo (p - δ) (p + δ)) ∧
      (∀ x ∈ Ioo (p - δ) (p + δ), (G x).re ∉ (a.reword w T).marks →
        Tendsto (fun z => vT (Φ z) - chi k * α z) (𝓝[QuantumZipper.H] (x : ℂ))
          (𝓝 ((a.reword w T).heights k (G x).re - e))) ∧
      (∃ B, ∀ z ∈ ball (p : ℂ) δ, 0 < z.im → |vT (Φ z) - chi k * α z| ≤ B) ∧
      ∀ x ∈ Ioo (p - δ) (p + δ),
        Tendsto (fun z => v (Φ z) - vT (Φ z)) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨hαc, hα⟩ := chart_arg C
  obtain ⟨δ, hδ, G, e, -, hsub, hRH, hup, hlow, hre⟩ :=
    chart_collar h hT0 hT C.cont C.diff C.inj hD hreal hαc hα hp
  have hW := drv_cont h
  have hT' : (0 : ℝ) ≤ T := T.coe_nonneg
  have hDo : IsOpen (QuantumZipper.H \ fwdHull a.toDrive.realDriver T) :=
    FwdHolo.isOpen_compl_fwdHull hW hT'
  have hDsub := off_hull_sub h hl hT
  have hvc : ContinuousOn vT (offLine a T) := fun z hz => (hvT z hz).1.continuousAt.continuousWithinAt
  have heq : EqOn vT (activeMean k w a T) (QuantumZipper.H \ fwdHull a.toDrive.realDriver T) :=
    eqOn_of_rep hDo sdiff_subset (hvc.mono hDsub) (activeMean_cont h k)
      (fun φ hφ => hvTr φ (hφ.trans hDsub)) hMT
  have hmem : ∀ x : ℝ, x ∈ Ioo (p - δ) (p + δ) → (x : ℂ) ∈ ball (p : ℂ) δ := by
    intro x hx
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hhalf : ∀ z ∈ ball (p : ℂ) δ, 0 < z.im → z ∈ halfDisk r := fun z hz hz' =>
    ⟨hz', hsub hz⟩
  have hval : ∀ z ∈ ball (p : ℂ) δ, 0 < z.im →
      vT (Φ z) - chi k * α z =
        (a.reword w T).mean k (G z) - chi k * ((deriv G z).arg + e) := by
    intro z hz hz'
    obtain ⟨-, h2, -, h4⟩ := hup z hz hz'
    rw [heq (hD (hhalf z hz hz'))]
    show (a.reword w T).mean k (fwdMap a.toDrive.realDriver T (Φ z)) -
      chiC k * (logDerivFwd a.toDrive.realDriver T (Φ z)).im - chi k * α z = _
    have h5 : chi k = chiC k := rfl
    rw [h2, ← h4, h5]; ring
  have hd : ∀ x ∈ Ioo (p - δ) (p + δ),
      HasDerivAt (fun y : ℝ => (G y).re) (deriv G x).re x := fun x hx =>
    ((hRH.diff.differentiableAt (isOpen_ball.mem_nhds (hmem x hx))).hasDerivAt).real_of_complex
  refine ⟨δ, hδ, G, chi k * e, hsub, ?_, fun x hx => (hd x hx).continuousAt.continuousWithinAt,
    fun x hx hxm => ?_, ?_, fun x hx => ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(hd x hx).deriv]
    exact hre _ (hmem x hx)
  · have hx' := hmem x hx
    have hGx : G x = (((G x).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hRH.real x hx'])
    have hev : ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), z ∈ ball (p : ℂ) δ ∧ 0 < z.im := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx'), self_mem_nhdsWithin]
        with z h1 h2
      exact ⟨h1, h2⟩
    have hGc : ContinuousAt G x :=
      (hRH.diff.differentiableAt (isOpen_ball.mem_nhds hx')).continuousAt
    have h1 : Tendsto G (𝓝[QuantumZipper.H] (x : ℂ))
        (𝓝[QuantumZipper.H] (((G x).re : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun z hz => (hup z hz.1 hz.2).1⟩
      rw [← hGx]; exact hGc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 := (((N4_1.mean_spec' k (a.reword w T)).2.2 _ hxm).comp h1)
    have h3 : Tendsto (fun z => (deriv G z).arg) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) := by
      have h4 : ContinuousAt (deriv G) x :=
        (hRH.deriv.diff.differentiableAt (isOpen_ball.mem_nhds hx')).continuousAt
      have h5 : (deriv G x).arg = 0 :=
        Complex.arg_eq_zero_iff.2 ⟨(hre _ hx').le, hRH.deriv.real x hx'⟩
      have h6 := (Complex.continuousAt_arg (Or.inl (hre _ hx'))).comp h4
      have h7 : Tendsto (fun z => (deriv G z).arg) (𝓝 (x : ℂ)) (𝓝 (deriv G x).arg) := h6
      rw [h5] at h7
      exact h7.mono_left nhdsWithin_le_nhds
    have h8 := h2.sub ((h3.add_const e).const_mul (chi k))
    rw [zero_add] at h8
    refine h8.congr' (hev.mono fun z hz => ?_)
    exact (hval z hz.1 hz.2).symm
  · obtain ⟨B, hB⟩ := (N4_1.mean_spec' k (a.reword w T)).2.1
    refine ⟨B + |chi k| * (π + |e|), fun z hz hz' => ?_⟩
    rw [hval z hz hz']
    refine (abs_sub _ _).trans (add_le_add (hB _ (hup z hz hz').1) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (Complex.abs_arg_le_pi _) le_rfl)) (abs_nonneg _)
  · exact odd_zero hRH hlow (fun z hz hz' => (hup z hz hz').1) hre
      (Φ := Φ) (W := a.toDrive.realDriver) (t := T) (fun z hz hz' => (hup z hz hz').2.2.1)
      (O := offLine a σ0) (fun z hz hz' => hm (hhalf z hz hz'))
      (e := fun z => v z - vT z) hodd (hmem x hx)

/-- A field given by a harmonic function reads in a side chart as that function, turned. -/
theorem coord_rep {M : HField} {A : Set ℂ} (hA : A ⊆ QuantumZipper.H)
    (hv : Harmonic A v) (hvr : Represents M A v) (C : SideChart c σs m r Φ L α ρ)
    (hm : MapsTo Φ (halfDisk r) A) (χ : ℝ) :
    Represents (coordField (hCap r) Φ α χ M) (halfDisk r) (fun z => v (Φ z) - χ * α z) ∧
      ContinuousOn (fun z => v (Φ z) - χ * α z) (halfDisk r) := by
  have hpt : points (hCap r) = halfDisk r := (N26_2.isOpen_halfDisk r).interior_eq
  have hi : InjOn Φ (halfDisk r) := C.inj.mono half_base
  have hαc := (chart_arg C).1
  have hvc : ContinuousOn (fun z => v (Φ z)) (halfDisk r) := by
    have h1 : ContinuousOn v A := fun z hz => (hv z hz).1.continuousAt.continuousWithinAt
    exact h1.comp C.diff.continuousOn hm
  refine ⟨?_, hvc.sub (continuousOn_const.mul hαc)⟩
  have hd : DifferentiableOn ℂ Φ (points (hCap r)) := hpt ▸ C.diff
  have hi' : InjOn Φ (points (hCap r)) := hpt ▸ hi
  have hm' : MapsTo Φ (points (hCap r)) (points hWin) := by
    rw [hpt]; exact fun z hz => hA (hm hz)
  have hd0 : ∀ z ∈ points (hCap r), deriv Φ z ≠ 0 := by
    rw [hpt]
    intro z hz
    have := N29_5Fin.dslope_ne_zero (N26_2.isOpen_halfDisk r) C.diff hi hz hz
    rwa [dslope_same] at this
  have hg : ContinuousOn (fun z => -χ * α z) (points (hCap r)) := by
    rw [hpt]; exact continuousOn_const.mul hαc
  have key := N27_1.CapRepresent.represents_pullAdd (U := hWin) (V := hCap r) (f := Φ)
    (g := fun z => -χ * α z) (h := M) (A := halfDisk r) (u := v) hd hi' hm' hd0 hg
    (fun φ hφ => hvr φ (hφ.trans hm.image_subset)) hvc
  intro φ hφ
  show pullAdd (hCap r) Φ (fun z => -χ * α z) M φ = _
  rw [key φ hφ]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show (v (Φ z) + -χ * α z) * φ z = (v (Φ z) - χ * α z) * φ z
  ring

end IGBlueprint.PrintedIV.Segment
