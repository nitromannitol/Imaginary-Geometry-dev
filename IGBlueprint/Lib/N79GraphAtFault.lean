import IGBlueprint.S79GaussianData
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N22_1Exhaust

/-!
# A fault of `AnnularCut.graphAt` (S79GaussianData)

`graphAt` chooses the ray function `F` after the field `h`.  A value of `F` at one field does not change
its law when single fields have probability zero.  So `F h` can follow any given arc, and a constant pair
satisfies `twoGraphs`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N79GraphAtFault
open IGBlueprint

/-- A value at one point of zero probability is free. -/
theorem hasLaw_update {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {F : Ω → X}
    {μ : Measure X} (h : HasLawOn P F μ) (x : Ω) (hx : P {x} = 0) (v : X) :
    HasLawOn P (Function.update F x v) μ := by
  have e : Function.update F x v =ᵐ[P] F := by
    have : ∀ᵐ y ∂P, y ∉ ({x} : Set Ω) := measure_eq_zero_iff_ae_notMem.mp hx
    filter_upwards [this] with y hy
    exact Function.update_of_ne (by simpa using hy) v F
  exact ⟨h.1.congr e.symm, (Measure.map_congr e).trans h.2⟩

/-- The same for the first component of a pair, the second component being kept. -/
theorem hasLaw_update_fst {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {μ : Measure (X × Y)}
    (h : HasLawOn P (fun g => (F g, G g)) μ) (x : Ω) (hx : P {x} = 0) (v : X) :
    HasLawOn P (fun g => (Function.update F x v g, G g)) μ := by
  have e : (fun g => (Function.update F x v g, G g)) =
      Function.update (fun g => (F g, G g)) x (v, G x) := by
    funext g
    by_cases hg : g = x
    · subst hg; simp
    · simp [Function.update_of_ne hg]
  rw [e]
  exact hasLaw_update h x hx _

/-- An arc inside a disc is a subarc of the geometry of a suitable `PlaneRay` from its first point. -/
theorem exists_ray_geometry (A : Curve) {a b : ℝ} (hab : a ≤ b) (w : ℂ) (ρ : ℝ)
    (hA : ∀ s ∈ Icc a b, A.run s ∈ pt '' Metric.ball w ρ) :
    ∃ (v : PlaneRay) (n : ℕ),
      value (A.run a) ∈ points (win (Metric.ball w ρ)) ∧
        (A.part a b).subarc
          (Ray.geometry (win (Metric.ball w ρ)) (value (A.run a)) (fun _ => v) n) := by
  let U : Window := win (Metric.ball w ρ)
  let z : ℂ := value (A.run a)
  show ∃ (v : PlaneRay) (n : ℕ), z ∈ points U ∧ (A.part a b).subarc (Ray.geometry U z (fun _ => v) n)
  have hUp : points U = Metric.ball w ρ := Metric.isOpen_ball.interior_eq
  have hfin : ∀ s ∈ Icc a b, A.run s = pt (value (A.run s)) ∧ value (A.run s) ∈ Metric.ball w ρ := by
    intro s hs
    obtain ⟨x, hx, e⟩ := hA s hs
    rw [← e]
    exact ⟨rfl, hx⟩
  have hzb : z ∈ Metric.ball w ρ := (hfin a ⟨le_rfl, hab⟩).2
  have hz : z ∈ points U := by rw [hUp]; exact hzb
  -- the arc, on the unit interval
  have hseg : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 → a + (b - a) * u ∈ Icc a b := by
    intro u hu
    have h1 := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 hab)
    have h2 := mul_nonneg (sub_nonneg.2 hab) hu.1
    exact ⟨by linarith, by linarith⟩
  let f : ℝ → ℂ := fun u => value (A.run (a + (b - a) * u)) - z
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) := by
    intro u hu
    refine (ContinuousAt.sub ?_ continuousAt_const).continuousWithinAt
    have hc : ContinuousAt (fun u : ℝ => A.run (a + (b - a) * u)) u :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run A).comp (by fun_prop)).continuousAt
    have hv : ContinuousAt value (A.run (a + (b - a) * u)) := by
      rw [(hfin _ (hseg u hu)).1]
      exact IGBlueprint.Lib.N1_1.continuousAt_value _
    exact hv.comp (x := u) hc
  -- the ray: it follows the arc up to time 0 and then jumps far away
  have hρ : 0 < ρ := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hzb)
  let far : ℂ := w - z + (ρ : ℂ)
  let η : ℝ → ℂ := fun x => if x ≤ 0 then f (Real.exp x) else far
  let v : PlaneRay := ⟨fun _ => 0, fun _ => 0, η⟩
  let D : Window := around U z
  have hUtop : U ≠ ⊤ := by
    intro h
    have : w + (ρ : ℂ) ∈ points U := by rw [h]; trivial
    rw [hUp, Metric.mem_ball, dist_eq_norm] at this
    simp [abs_of_pos hρ] at this
  have hDp : points D = {y : ℂ | y + z ∈ Metric.ball w ρ} := by
    have hD : D = win {y : ℂ | y + z ∈ points U} := if_neg hUtop
    rw [hD, hUp]
    exact (Metric.isOpen_ball.preimage (continuous_add_const z)).interior_eq
  have hDball : points D = Metric.ball (w - z) ρ := by
    rw [hDp]
    ext y
    simp only [mem_setOf_eq, Metric.mem_ball, dist_eq_norm]
    rw [show y + z - w = y - (w - z) by ring]
  have h0D : (0 : ℂ) ∈ points D := by
    rw [hDp]; simpa using hzb
  have hDc : IsConnected (points D) := by
    rw [hDball]
    exact (convex_ball _ _).isConnected ⟨w - z, Metric.mem_ball_self hρ⟩
  have hE : Exhausts D (exhauster D) :=
    Classical.epsilon_spec (IGBlueprint.Lib.N22_1.exists_exhausts hDc h0D)
  -- the arc lies in one window of the exhaustion
  have hK : IsCompact (f '' Icc (0 : ℝ) 1) := isCompact_Icc.image_of_continuousOn hf
  have hKD : f '' Icc (0 : ℝ) 1 ⊆ points D := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hDp]
    simpa [f] using (hfin _ (hseg u hu)).2
  have hmono : Monotone fun n => points (exhauster D n) := by
    apply monotone_nat_of_le_succ
    intro n
    exact subset_closure.trans (hE.1 n).2.2
  obtain ⟨n, hn⟩ : ∃ n, f '' Icc (0 : ℝ) 1 ⊆ points (exhauster D n) := by
    refine hK.elim_directed_cover _ (fun n => (exhauster D n).isOpen) ?_ hmono.directed_le
    show f '' Icc (0 : ℝ) 1 ⊆ ⋃ n, points (exhauster D n)
    rw [hE.2]
    exact hKD
  have hfar : far ∉ points (exhauster D n) := by
    intro h
    have hsub : points (exhauster D n) ⊆ points D :=
      subset_closure.trans (hE.1 n).1.2.2.2
    have := hsub h
    rw [hDball, Metric.mem_ball, dist_eq_norm] at this
    simp [far, abs_of_pos hρ] at this
  have hexit : v.exitTime (exhauster D n) = 0 := by
    have : {s : ℝ | v.η s ∉ points (exhauster D n)} = Ioi 0 := by
      ext s
      by_cases hs : s ≤ 0
      · have : η s ∈ points (exhauster D n) := by
          simp only [η, if_pos hs]
          exact hn ⟨_, ⟨(Real.exp_pos s).le, Real.exp_le_one_iff.2 hs⟩, rfl⟩
        simp [v, this, not_lt.2 hs]
      · have h' : η s = far := if_neg hs
        simp [v, h', hfar, not_le.1 hs]
    rw [PlaneRay.exitTime, this, csInf_Ioi]
  -- the stopped ray is the arc seen from `z`
  let p : RawCurve := ⟨fun u => pt (f u), by
    exact OnePoint.continuous_coe.comp (hf.comp_continuous continuous_subtype_val fun u => u.2)⟩
  have hpath : v.exitPath (exhauster D n) = Curve.ofRaw p := by
    rw [PlaneRay.exitPath, hexit, PlaneRay.prefixTo]
    apply IGBlueprint.Lib.N17_2Chart.ofFun_eq
    intro u
    show pt (f u) = _
    by_cases hu : (u : ℝ) ≤ 0
    · have hu0 : (u : ℝ) = 0 := le_antisymm hu u.2.1
      have : f u = 0 := by simp [f, z, hu0]
      rw [if_pos hu, this]
    · have hu' : 0 < (u : ℝ) := not_le.1 hu
      have hlog : Real.log u ≤ 0 := Real.log_nonpos hu'.le u.2.2
      rw [if_neg hu]
      simp only [v, η, zero_add, if_pos hlog, Real.exp_log hu']
  have hgeo : Ray.geometry U z (fun _ => v) n = A.part a b := by
    show (v.exitPath (exhauster D n)).map (translate z) = _
    rw [hpath]
    have hKs : IsCompact (range p) := isCompact_range p.continuous
    have hg : ContinuousOn (translate z) (range p) := by
      have : Continuous (translate z) := by
        unfold translate atInfinity
        exact (Homeomorph.addRight z).onePointCongr.continuous
      exact this.continuousOn
    rw [IGBlueprint.Lib.N17_2Chart.map_ofRaw hKs (fun u => mem_range_self u) hg]
    symm
    apply IGBlueprint.Lib.N17_2Chart.ofFun_eq
    intro u
    show translate z (pt (f u)) = A.run (a + (b - a) * u)
    have e : translate z (pt (f u)) = pt (f u + z) := rfl
    rw [e]
    show pt (value (A.run (a + (b - a) * u)) - z + z) = _
    rw [sub_add_cancel]
    exact ((hfin _ (hseg u u.2)).1).symm
  refine ⟨v, n, hz, 0, unitInterval.zero_mem, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [hgeo]
  exact IGBlueprint.Lib.N1_1.part_zero_one _

/-- The conditions of `graphAt` that do not see the field. -/
def Topological (I : AnnularCut) (s : Bool) (A : Curve) :=
  A.Simple ∧ A.start = I.start s ∧ A.finish ∈ I.oneEdge ∧
    A.firstTime I.oneEdge = 1 ∧ A.trace ⊆ closure I.strip

/-- The rays that `graphAt` asks for exist, from every point of every disc of the strip. -/
def RaysExist (p : PairParameters) (I : AnnularCut) (s : Bool) :=
  ∀ (w : ℂ) (ρ : ℝ) (z : ℂ), z ∈ points (win (Metric.ball w ρ)) →
    onSphere (win (Metric.ball w ρ)) ⊆ I.strip →
    ∃ (F : Fld I.window → Ray) (m : ℂ → ℝ),
      HasLawOn (I.gaussian p)
        (fun g => (F g, moveField (around (win (Metric.ball w ρ)) z) z
          ((if s then p.d / (chi p.q) else 0) * chi p.q)
          (I.angularField p g (win (Metric.ball w ρ)))))
        (maximal (p.seed 0) (around (win (Metric.ball w ρ)) z) m)

/-- Every curve with the topological conditions is a graph, for every field. -/
theorem graphAt_of_topological (p : PairParameters) (I : AnnularCut) (s : Bool) (A : Curve)
    (hatom : ∀ h, I.gaussian p {h} = 0) (hray : RaysExist p I s) (hA : Topological I s A)
    (h : Fld I.window) : I.graphAt p h s A := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  intro t ht hts
  obtain ⟨x, hx, hxt⟩ := hts
  have hopen : IsOpen {y : ℂ | y.re ∈ Ioo 0 I.modulus} := isOpen_Ioo.preimage Complex.continuous_re
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen x hx
  have hN : A.run ⁻¹' (pt '' Metric.ball x ρ) ∈ 𝓝 t := by
    refine (IGBlueprint.Lib.N17_2Window.continuous_run A).continuousAt.preimage_mem_nhds ?_
    rw [← hxt]
    exact (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds ⟨x, Metric.mem_ball_self hρ, rfl⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior t (mem_interior_iff_mem_nhds.2 hN)
  let ε := min (δ / 2) (min (t / 2) ((1 - t) / 2))
  have hε : 0 < ε := lt_min (half_pos hδ) (lt_min (half_pos ht.1) (half_pos (sub_pos.2 ht.2)))
  have hε1 : ε ≤ δ / 2 := min_le_left _ _
  have hε2 : ε ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ (1 - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have harc : ∀ r ∈ Icc (t - ε) (t + ε), A.run r ∈ pt '' Metric.ball x ρ := by
    intro r hr
    have hr' : r ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    exact interior_subset (s := A.run ⁻¹' (pt '' Metric.ball x ρ)) (hsub hr')
  obtain ⟨v, n, hz, hsubarc⟩ := exists_ray_geometry A (a := t - ε) (b := t + ε) (by linarith) x ρ harc
  have hUs : onSphere (win (Metric.ball x ρ)) ⊆ I.strip := by
    have e : points (win (Metric.ball x ρ)) = Metric.ball x ρ := Metric.isOpen_ball.interior_eq
    unfold onSphere
    rw [e]
    exact image_mono hball
  obtain ⟨F, m, hF⟩ := hray x ρ _ hz hUs
  refine ⟨win (Metric.ball x ρ), value (A.run (t - ε)), t - ε, t + ε, n,
    Function.update F h (fun _ => v), m, hz, hUs, by linarith, by linarith, by linarith, by linarith,
    hasLaw_update_fst hF h (hatom h) _, ?_⟩
  rw [Function.update_self]
  exact hsubarc

/-- A constant pair satisfies `twoGraphs`: the clause does not determine the paths. -/
theorem twoGraphs_const (p : PairParameters) (I : AnnularCut) (X : DirectedPair)
    (hatom : ∀ h, I.gaussian p {h} = 0) (hray : ∀ s, RaysExist p I s)
    (h1 : Topological I false X.1) (h2 : Topological I true X.2) :
    I.twoGraphs p (fun _ => X) :=
  ⟨aemeasurable_const, Eventually.of_forall fun h =>
    ⟨graphAt_of_topological p I false X.1 hatom (hray false) h1 h,
      graphAt_of_topological p I true X.2 hatom (hray true) h2 h⟩⟩

end IGBlueprint.Lib.N79GraphAtFault
