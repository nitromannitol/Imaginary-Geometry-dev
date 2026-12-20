import IGBlueprint.Lib.N62_4DiskLaunch
import IGBlueprint.Lib.N62_4SymmetricDisk
import IGBlueprint.Lib.N5_3LiftDivide

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex Metric
open scoped ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open N4_1 N6_3Nest

/-- All of the rational nested unit-disk radii form a fixed countable
index space. -/
def DiskRadii := {p : ℚ × ℚ × ℚ // 0<p.1 ∧ p.1<p.2.1 ∧ p.2.1<p.2.2 ∧ p.2.2<1}

instance : Countable DiskRadii := inferInstanceAs (Countable {p : ℚ × ℚ × ℚ // _})

def diskRadiiNest (i : DiskRadii) : Nest := diskNest i.1.1 i.1.2.1 i.1.2.2

theorem diskRadiiNest_valid (i : DiskRadii) : (diskRadiiNest i).valid :=
  diskNest_valid (by exact_mod_cast i.2.1) (by exact_mod_cast i.2.2.1) (by exact_mod_cast i.2.2.2.1)

/-- The random analytic launch is tested only on the Borel good set and
when its real diameter contains no separated force site. -/
def diskCodeValid {X : Type} (Good : Set X) (F : X → ℂ → ℂ) (i : DiskRadii) : Set (Word × X) :=
  let c : ℝ := i.1.2.2
  (Prod.snd ⁻¹' Good) ∩ {p : Word × X | ∀ s,∀ y∈p.1.sites s,
    y∈Icc (F p.2 ((-c:ℝ):ℂ)).re (F p.2 (c:ℂ)).re → y=0}

theorem measurableSet_diskCodeValid {X : Type} [MeasurableSpace X]
    {Good : Set X} (hGood : MeasurableSet Good) {F : X → ℂ → ℂ}
    (hF : Measurable fun p : X × ℂ=>F p.1 p.2) (i : DiskRadii) :
    MeasurableSet (diskCodeValid Good F i) :=
  (measurable_snd hGood).inter (measurableSet_diskClear hF (i.1.2.2:ℝ))

/-- The exact determinant and log derivative conditions of a good
analytic code imply the original launch certificate and the opening-word
matching on every marked-clear rational nest. -/
theorem disk_code_certificate {X : Type} {Good : Set X} {F A : X → ℂ → ℂ} {x : X}
    {i : DiskRadii} {w : Word} (hw : w.ready) (hV : (w,x)∈diskCodeValid Good F i)
    (k : ℝ) (h0 : F x 0=0) (hd : DifferentiableOn ℂ (F x) (ball 0 1))
    (hi : InjOn (F x) (ball 0 1)) (hAd : DifferentiableOn ℂ (A x) (ball 0 1))
    (hder : ∀ z∈ball (0:ℂ) 1,deriv (F x) z=exp (A x z))
    (hFs : ∀ z∈ball (0:ℂ) 1,F x (conj z)=conj (F x z))
    (hAs : ∀ z∈ball (0:ℂ) 1,A x (conj z)=conj (A x z)) :
    ∃ L : Launch,L.word=w ∧ L.valid (diskRadiiNest i) ∧
      (identityLaunch (openingWord w)).matchesOn (diskRadiiNest i) k L ∧
      EqOn (F x) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) ∧
      EqOn (fun z=>(A x z).im) L.arg (points (diskRadiiNest i).middle.inside) ∧
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside), value z∈QuantumZipper.Hbar ∧
        Tendsto (fun u=>pt (F x u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) := by
  let a : ℝ := i.1.1
  let b : ℝ := i.1.2.1
  let c : ℝ := i.1.2.2
  have ha : 0<a := by dsimp [a]; exact_mod_cast i.2.1
  have hab : a<b := by dsimp [a,b]; exact_mod_cast i.2.2.1
  have hbc : b<c := by dsimp [b,c]; exact_mod_cast i.2.2.2.1
  have hc : c<1 := by dsimp [c]; exact_mod_cast i.2.2.2.2
  have hc0 : 0<c := ha.trans (hab.trans hbc)
  have hreal {P : ℂ → ℂ} (hP : ∀ z∈ball (0:ℂ) 1,P (conj z)=conj (P z))
      {y : ℝ} (hy : (y:ℂ)∈ball (0:ℂ) 1) : (P y).im=0 := by
    have h := hP y hy
    rw [conj_ofReal] at h
    exact conj_eq_iff_im.mp h.symm
  have hpos {y : ℝ} (hy : (y:ℂ)∈ball (0:ℂ) 1) : 0<deriv (F x) y := by
    rw [hder _ hy]
    have he : A x y=((A x y).re:ℂ) := Complex.ext rfl (by simp [hreal hAs hy])
    rw [he,←ofReal_exp]
    exact Complex.pos_iff.mpr ⟨by change 0<Real.exp (A x y).re; exact Real.exp_pos _,by rfl⟩
  have hp0 : 0<deriv (F x) 0 := by simpa using hpos (y:=0) (by simp)
  have hFU := symmetric_disk_upper hd hi hp0 hFs
  have hH : MapsTo (F x) (halfDisk 1) QuantumZipper.H := fun z hz=>hFU ⟨hz.2,hz.1⟩
  have hL : Lift (halfDisk 1) (F x) (fun z=>(A x z).im) := by
    refine ⟨continuous_im.comp_continuousOn (hAd.continuousOn.mono inter_subset_right),?_⟩
    intro z hz
    rw [hder z hz.2]
    exact N4_5X.argOf_exp _
  have hball (y : ℝ) (hy : y∈Icc (-c) c) : (y:ℂ)∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs]
    exact (abs_le.mpr hy).trans_lt hc
  have hD (y : ℝ) (hy : y∈Icc (-c) c) :
      HasDerivAt (fun y : ℝ=>(F x y).re) (deriv (F x) y).re y :=
    ((hd.differentiableAt (isOpen_ball.mem_nhds (hball y hy))).hasDerivAt).real_of_complex
  have hm : StrictMonoOn (fun y : ℝ=>(F x y).re) (Icc (-c) c) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy=>(hD y hy).continuousAt.continuousWithinAt)
    intro y hy
    have hy' := interior_subset hy
    rw [(hD y hy').deriv]
    exact (Complex.pos_iff.mp (hpos (hball y hy'))).1
  let L := diskLaunch w (F x) (fun z=>(A x z).im)
  obtain ⟨hvalid,hlim⟩ := diskLaunch_valid ha hab hbc hc hw h0 hd.continuousOn hi hd hH hL
    (fun y hy=>hreal hFs (hball y hy)) hm
  have hclear : ∀ s,∀ y∈L.word.sites s,y∈Icc (L.wall (-c)) (L.wall c) → y=0 := by
    intro s y hy hmem
    apply hV.2 s y hy
    change y∈Icc (F x ((-c:ℝ):ℂ)).re (F x (c:ℂ)).re
    simpa [L,Launch.wall,diskLaunch,realPt,N4_1.value_pt] using hmem
  have harg : ∀ y∈Ioo (-c) c,Tendsto L.arg (𝓝[points (hCap c)] (y:ℂ)) (𝓝 0) := by
    intro y hy
    have hyB := hball y (Ioo_subset_Icc_self hy)
    change Tendsto (fun z=>(A x z).im) _ _
    rw [←hreal hAs hyB]
    exact ((continuous_im.continuousAt.comp (hAd.continuousOn.continuousAt (isOpen_ball.mem_nhds hyB))).tendsto).mono_left nhdsWithin_le_nhds
  have hmatch := matches_opening_reference (diskRadiiNest_valid i) k hvalid hclear harg
  exact ⟨L,rfl,hvalid,hmatch,fun _ _=>rfl,fun _ _=>rfl,hlim⟩

end IGBlueprint.Lib.N62_4
