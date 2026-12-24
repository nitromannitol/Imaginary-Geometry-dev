import IGBlueprint.Lib.N40_4FinPrt
import IGBlueprint.Lib.N78_TrlFinGod
import IGBlueprint.Lib.N78_MxlTrn

/-! Node 78.1. Taken over from `proposals/open-pieces/78.1/TrialProofs.lean.txt` of the other group, l. 7688 to 8635, with text and names unchanged,
over the common words `N78_1FinWrd`. The seed in the chart of its lens is measurable. -/

section
/-! `SeedMeasurable` of node 78.1: the set on which the lens of the seed exists is null measurable, and the seed in its chart
depends measurably on the paths. The lens is described by Borel data (its lifted map, its chart and the parameters of its two
walls), and the data give the lens back. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Function Bornology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.SeedM
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-! ### The data of a lens -/

abbrev Hs := {z : ℂ // z ∈ H}

theorem isOpen_Hs : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

instance : LocallyCompactSpace Hs := isOpen_Hs.isOpenEmbedding_subtypeVal.locallyCompactSpace

instance : PolishSpace Hs := isOpen_Hs.polishSpace

instance : Nonempty Hs := ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩⟩

abbrev Kh := {q : Sph // q ∈ closure half}

instance : CompactSpace Kh := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

def kh (w : Hs) : Kh := ⟨pt w.1, subset_closure ⟨w.1, w.2, rfl⟩⟩
def kr (x : ℝ) : Kh := ⟨pt (x : ℂ), N4_5.pt_mem_closure_half (by simp)⟩
def kp : Kh := ⟨pole, N4_5.pole_mem_closure_half⟩

theorem continuous_kr : Continuous kr :=
  (OnePoint.continuous_coe.comp Complex.continuous_ofReal).subtype_mk _

instance instPolishHC : PolishSpace C(Hs, ℂ) := LQGMetric.polishSpace_continuousMap _ _

instance instPolishKS : PolishSpace C(Kh, Sph) := by
  let _ := CurveBorel.sphMetric
  have := CurveBorel.sph_secondCountable
  exact inferInstance

/-- Lifted map, chart, parameters of the walls, wall times at the rational points, and the seed. -/
abbrev Dt := (C(Hs, ℂ) × C(Kh, Sph)) × (ℝ × ℝ × ℝ × ℝ) × ((ℚ → ℝ) × (ℚ → ℝ)) × Hs

def Dt.F (d : Dt) : C(Hs, ℂ) := d.1.1
def Dt.c (d : Dt) : C(Kh, Sph) := d.1.2
def Dt.s0 (d : Dt) : ℝ := d.2.1.1
def Dt.s1 (d : Dt) : ℝ := d.2.1.2.1
def Dt.t0 (d : Dt) : ℝ := d.2.1.2.2.1
def Dt.t1 (d : Dt) : ℝ := d.2.1.2.2.2
def Dt.τ (d : Dt) : ℚ → ℝ := d.2.2.1.1
def Dt.σ (d : Dt) : ℚ → ℝ := d.2.2.1.2
def Dt.u (d : Dt) : Hs := d.2.2.2

def ext0 (F : Hs → ℂ) (z : ℂ) : ℂ := if h : z ∈ H then F ⟨z, h⟩ else 0

theorem ext0_eq (F : Hs → ℂ) {z : ℂ} (h : z ∈ H) : ext0 F z = F ⟨z, h⟩ := dite_eq_left h

theorem isClosed_diff : IsClosed {F : C(Hs, ℂ) | DifferentiableOn ℂ (ext0 F) H} := by
  refine IsSeqClosed.isClosed fun u F hu hF => ?_
  have h1 := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hF
  have h2 : TendstoLocallyUniformlyOn (fun n => ext0 (u n)) (ext0 F) atTop H := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have e : ∀ f : C(Hs, ℂ), (fun x : Hs => ext0 f x) = f := fun f => funext fun x => ext0_eq f x.2
    have e1 : (fun (n : ℕ) (x : H) => ext0 (u n) x) = fun n => (u n : Hs → ℂ) := funext fun n => e (u n)
    have e2 : (ext0 F ∘ Subtype.val : H → ℂ) = F := e F
    rw [e1, e2]; exact h1
  exact h2.differentiableOn (Eventually.of_forall hu) isOpen_Hs

structure Data (f g : ℝ → ℂ) (z : ℂ) (d : Dt) : Prop where
  diff : DifferentiableOn ℂ (ext0 d.F) H
  chart : ∀ w : Hs, d.c (kh w) = packed (d.F w)
  inj : Injective d.c
  off : ∀ w : Hs, ∀ t : ℝ, d.F w ≠ f t ∧ d.F w ≠ g t
  s : 0 ≤ d.s0 ∧ d.s0 < d.s1 ∧ d.s1 ≤ 1
  t : 0 ≤ d.t0 ∧ d.t0 < d.t1 ∧ d.t1 ≤ 1
  e0 : d.c (kr 0) = pt (lineArc f d.s0) ∧ d.c (kr 0) = pt (lineArc g d.t0)
  e1 : d.c kp = pt (lineArc f d.s1) ∧ d.c kp = pt (lineArc g d.t1)
  right : ∀ q : ℚ, 0 < q → d.τ q ∈ Icc d.s0 d.s1 ∧ d.c (kr q) = pt (lineArc f (d.τ q))
  left : ∀ q : ℚ, q < 0 → d.σ q ∈ Icc d.t0 d.t1 ∧ d.c (kr q) = pt (lineArc g (d.σ q))
  seed : d.u.1.im = 1 ∧ d.F d.u = z
  up : z ∈ upSet f
  down : z ∈ downSet g

/-! ### The walls -/

theorem packed_eq (w : ℂ) : packed w = pt (pk w) := rfl

theorem packed_inj : Injective packed := LeftInverse.injective (g := unpack) IGBlueprint.Lib.N29_5.unpack_packed

theorem pt_inj : Injective pt := fun _ _ h => OnePoint.coe_injective h

/-- A chart value on a half line lies on the arc if it does so at the rational points. -/
theorem mem_arc_of_rat {f : ℝ → ℂ} (hf : ProperLine f) {s0 s1 : ℝ} (h0 : 0 ≤ s0) (h1 : s1 ≤ 1) (c : C(Kh, Sph))
    (U : Set ℝ) (hU : IsOpen U) (h : ∀ q : ℚ, (q : ℝ) ∈ U → c (kr q) ∈ (fun s => pt (lineArc f s)) '' Icc s0 s1)
    {x : ℝ} (hx : x ∈ U) : c (kr x) ∈ (fun s => pt (lineArc f s)) '' Icc s0 s1 := by
  have hcl : IsClosed ((fun s => pt (lineArc f s)) '' Icc s0 s1) :=
    (isCompact_Icc.image_of_continuousOn
      (OnePoint.continuous_coe.comp_continuousOn ((lineArc_continuousOn hf).mono (Icc_subset_Icc h0 h1)))).isClosed
  have hcont : Continuous fun y : ℝ => c (kr y) := c.continuous.comp continuous_kr
  have hsub : U ∩ range ((↑) : ℚ → ℝ) ⊆ (fun y : ℝ => c (kr y)) ⁻¹' ((fun s => pt (lineArc f s)) '' Icc s0 s1) := by
    rintro y ⟨hy, q, rfl⟩
    exact h q hy
  exact closure_minimal hsub (hcl.preimage hcont) (Rat.denseRange_cast.open_subset_closure_inter hU hx)

/-- The closure of the image of a half line runs through the whole arc. -/
theorem arc_covered {f : ℝ → ℂ} (hf : ProperLine f) {s0 s1 : ℝ} (h0 : 0 ≤ s0) (hs : s0 < s1) (h1 : s1 ≤ 1)
    (c : C(Kh, Sph)) (P : Set Kh) (hP : IsPreconnected P)
    (hsub : ∀ p ∈ P, c p ∈ (fun s => pt (lineArc f s)) '' Icc s0 s1)
    (hz : ∃ p ∈ P, c p = pt (lineArc f s0)) (ho : ∃ p ∈ P, c p = pt (lineArc f s1))
    {s : ℝ} (hsI : s ∈ Icc s0 s1) : ∃ p ∈ P, c p = pt (lineArc f s) := by
  have hI : Icc s0 s1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0 h1
  set e : Icc s0 s1 → Sph := fun s => pt (lineArc f s.1) with he
  have hec : Continuous e :=
    OnePoint.continuous_coe.comp ((lineArc_continuousOn hf).mono hI).restrict
  have hei : Injective e := fun a b hab =>
    Subtype.ext (lineArc_injOn hf (hI a.2) (hI b.2) (pt_inj hab))
  have hemb : IsEmbedding e := (hec.isClosedEmbedding hei).isEmbedding
  have hr : c '' P ⊆ range e := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨y, hy, hye⟩ := hsub p hp
    exact ⟨⟨y, hy⟩, hye⟩
  have ht : IsPreconnected (e ⁻¹' (c '' P)) := by
    refine hemb.isInducing.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset hr]
    exact hP.image c c.continuous.continuousOn
  have hord : OrdConnected (Subtype.val '' (e ⁻¹' (c '' P))) :=
    (ht.image _ continuous_subtype_val.continuousOn).ordConnected
  have m0 : s0 ∈ Subtype.val '' (e ⁻¹' (c '' P)) := by
    obtain ⟨p, hp, hpe⟩ := hz
    exact ⟨⟨s0, left_mem_Icc.2 hs.le⟩, ⟨p, hp, hpe⟩, rfl⟩
  have m1 : s1 ∈ Subtype.val '' (e ⁻¹' (c '' P)) := by
    obtain ⟨p, hp, hpe⟩ := ho
    exact ⟨⟨s1, right_mem_Icc.2 hs.le⟩, ⟨p, hp, hpe⟩, rfl⟩
  obtain ⟨a, ⟨p, hp, hpe⟩, ha⟩ := hord.out m0 m1 hsI
  exact ⟨p, hp, hpe.trans (by rw [← ha])⟩

/-- A wall: the chart on a half line is the open arc between its values at the two ends. -/
theorem wall {f : ℝ → ℂ} (hf : ProperLine f) {s0 s1 : ℝ} (h0 : 0 ≤ s0) (hs : s0 < s1) (h1 : s1 ≤ 1)
    (c : C(Kh, Sph)) (hci : Injective c) (e0 : c (kr 0) = pt (lineArc f s0)) (e1 : c kp = pt (lineArc f s1))
    (U : Set ℝ) (hU : IsOpen U) (hUc : IsPreconnected U) (hU0 : (0 : ℝ) ∉ U) (hcl0 : (0 : ℝ) ∈ closure U)
    (l : Filter ℝ) [l.NeBot] (hl : ∀ᶠ x in l, x ∈ U) (htop : Tendsto (fun x : ℝ => pt (x : ℂ)) l (𝓝 pole))
    (hclosed : ∀ x, x ∈ closure U → x = 0 ∨ x ∈ U)
    (hfar : IsClosed (insert pole ((fun x : ℝ => pt (x : ℂ)) '' closure U)))
    (h : ∀ q : ℚ, (q : ℝ) ∈ U → c (kr q) ∈ (fun s => pt (lineArc f s)) '' Icc s0 s1) :
    (∀ x ∈ U, ∃ s ∈ Ioo s0 s1, c (kr x) = pt (lineArc f s)) ∧
      (∀ s ∈ Ioo s0 s1, ∃ x ∈ U, c (kr x) = pt (lineArc f s)) := by
  have hI : Icc s0 s1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0 h1
  have harc := fun x (hx : x ∈ U) => mem_arc_of_rat hf h0 h1 c U hU h hx
  have hkr : ∀ x y : ℝ, kr x = kr y → x = y := fun x y he =>
    Complex.ofReal_injective (pt_inj (congrArg Subtype.val he))
  have hkp : ∀ x : ℝ, kr x ≠ kp := fun x he => OnePoint.coe_ne_infty (x : ℂ) (congrArg Subtype.val he)
  constructor
  · intro x hx
    obtain ⟨s, hsI, hse⟩ := harc x hx
    refine ⟨s, ⟨lt_of_le_of_ne hsI.1 fun hc => ?_, lt_of_le_of_ne hsI.2 fun hc => ?_⟩, hse.symm⟩
    · have : c (kr x) = c (kr 0) := by rw [← hse, e0, hc]
      exact hU0 (hkr _ _ (hci this) ▸ hx)
    · have : c (kr x) = c kp := by rw [← hse, e1, hc]
      exact hkp x (hci this)
  · intro s hsI
    set P : Set Kh := closure (kr '' U) with hPd
    have hP : IsPreconnected P := (hUc.image kr continuous_kr.continuousOn).closure
    have hk0 : kr 0 ∈ P := image_closure_subset_closure_image continuous_kr ⟨0, hcl0, rfl⟩
    have hkP : kp ∈ P := by
      have ht : Tendsto kr l (𝓝 kp) := tendsto_subtype_rng.2 htop
      exact mem_closure_of_tendsto ht (hl.mono fun x hx => mem_image_of_mem _ hx)
    have hAcl : IsClosed (c ⁻¹' ((fun s => pt (lineArc f s)) '' Icc s0 s1)) :=
      ((isCompact_Icc.image_of_continuousOn
        (OnePoint.continuous_coe.comp_continuousOn ((lineArc_continuousOn hf).mono hI))).isClosed).preimage c.continuous
    have hsub : ∀ p ∈ P, c p ∈ (fun s => pt (lineArc f s)) '' Icc s0 s1 := fun p hp =>
      closure_minimal (s := kr '' U) (by rintro _ ⟨x, hx, rfl⟩; exact harc x hx) hAcl hp
    obtain ⟨p, hp, hpe⟩ := arc_covered hf h0 hs h1 c P hP hsub ⟨_, hk0, e0⟩ ⟨_, hkP, e1⟩ (Ioo_subset_Icc_self hsI)
    have hpv : p.1 ∈ insert pole ((fun x : ℝ => pt (x : ℂ)) '' closure U) := by
      have : P ⊆ Subtype.val ⁻¹' insert pole ((fun x : ℝ => pt (x : ℂ)) '' closure U) := by
        refine closure_minimal ?_ (hfar.preimage continuous_subtype_val)
        rintro _ ⟨x, hx, rfl⟩
        exact Or.inr ⟨x, subset_closure hx, rfl⟩
      exact this hp
    rcases hpv with hpv | ⟨x, hx, hxe⟩
    · have : p = kp := Subtype.ext hpv
      rw [this, e1] at hpe
      exact absurd (lineArc_injOn hf (hI (right_mem_Icc.2 hs.le)) (hI (Ioo_subset_Icc_self hsI)) (pt_inj hpe))
        hsI.2.ne'
    · have hpx : p = kr x := Subtype.ext hxe.symm
      rcases hclosed x hx with rfl | hxU
      · rw [hpx, e0] at hpe
        exact absurd (lineArc_injOn hf (hI (left_mem_Icc.2 hs.le)) (hI (Ioo_subset_Icc_self hsI)) (pt_inj hpe))
          hsI.1.ne
      · exact ⟨x, hxU, hpx ▸ hpe⟩

theorem tendsto_pt_cobounded {l : Filter ℝ} (h : Tendsto (fun x : ℝ => (x : ℂ)) l (cobounded ℂ)) :
    Tendsto (fun x : ℝ => pt (x : ℂ)) l (𝓝 pole) := by
  have h2 : Tendsto ((↑) : ℂ → OnePoint ℂ) (coclosedCompact ℂ) (𝓝 (OnePoint.infty)) := OnePoint.tendsto_coe_infty
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h2
  exact h2.comp h

theorem isClosed_insert_pole {S : Set ℝ} (hS : IsClosed S) :
    IsClosed (insert pole ((fun x : ℝ => pt (x : ℂ)) '' S)) := by
  have hinf : (OnePoint.infty : Sph) ∈ insert pole ((fun x : ℝ => pt (x : ℂ)) '' S) := mem_insert _ _
  refine (OnePoint.isClosed_iff_of_mem hinf).2 ?_
  have e : ((↑) : ℂ → OnePoint ℂ) ⁻¹' insert pole ((fun x : ℝ => pt (x : ℂ)) '' S) = ((↑) : ℝ → ℂ) '' S := by
    ext z
    constructor
    · rintro (h | ⟨x, hx, h⟩)
      · exact absurd h (OnePoint.coe_ne_infty z)
      · exact ⟨x, hx, OnePoint.coe_injective h⟩
    · rintro ⟨x, hx, rfl⟩
      exact Or.inr ⟨x, hx, rfl⟩
  rw [e]
  exact Complex.isometry_ofReal.isClosedEmbedding.isClosedMap S hS

/-- Both walls of the data. -/
theorem walls_of_data {f g : ℝ → ℂ} (h : Core f g) {z : ℂ} {d : Dt} (hd : Data f g z d) :
    ((∀ x : ℝ, 0 < x → ∃ s ∈ Ioo d.s0 d.s1, d.c (kr x) = pt (lineArc f s)) ∧
      (∀ s ∈ Ioo d.s0 d.s1, ∃ x : ℝ, 0 < x ∧ d.c (kr x) = pt (lineArc f s))) ∧
    ((∀ x : ℝ, x < 0 → ∃ s ∈ Ioo d.t0 d.t1, d.c (kr x) = pt (lineArc g s)) ∧
      (∀ s ∈ Ioo d.t0 d.t1, ∃ x : ℝ, x < 0 ∧ d.c (kr x) = pt (lineArc g s))) := by
  constructor
  · refine wall h.lf hd.s.1 hd.s.2.1 hd.s.2.2 d.c hd.inj hd.e0.1 hd.e1.1 (Ioi 0) isOpen_Ioi isPreconnected_Ioi
      (lt_irrefl (0 : ℝ)) (by rw [closure_Ioi]; exact self_mem_Ici) atTop (Ioi_mem_atTop 0)
      (tendsto_pt_cobounded ?_) (fun x hx => ?_) (isClosed_insert_pole isClosed_closure) fun q hq => ?_
    · exact tendsto_norm_atTop_iff_cobounded.1 (by simpa using tendsto_abs_atTop_atTop (G := ℝ))
    · rw [closure_Ioi] at hx
      exact (eq_or_lt_of_le (mem_Ici.1 hx)).imp Eq.symm id
    · have hq' : 0 < q := by exact_mod_cast (show (0 : ℝ) < q from hq)
      exact ⟨_, (hd.right q hq').1, (hd.right q hq').2.symm⟩
  · refine wall h.lg hd.t.1 hd.t.2.1 hd.t.2.2 d.c hd.inj hd.e0.2 hd.e1.2 (Iio 0) isOpen_Iio isPreconnected_Iio
      (lt_irrefl (0 : ℝ)) (by rw [closure_Iio]; exact self_mem_Iic) atBot (Iio_mem_atBot 0)
      (tendsto_pt_cobounded ?_) (fun x hx => ?_) (isClosed_insert_pole isClosed_closure) fun q hq => ?_
    · exact tendsto_norm_atTop_iff_cobounded.1 (by simpa using tendsto_abs_atBot_atTop (G := ℝ))
    · rw [closure_Iio] at hx
      exact (eq_or_lt_of_le (mem_Iic.1 hx)).imp id id
    · have hq' : q < 0 := by exact_mod_cast (show (q : ℝ) < 0 from hq)
      exact ⟨_, (hd.left q hq').1, (hd.left q hq').2.symm⟩

theorem notMem_of_up {f : ℝ → ℂ} {y : ℂ} (h : y ∈ upSet f) : y ∉ range f := by
  obtain ⟨t, ht⟩ := (show ∀ᶠ t : ℝ in atTop, y ∈ connectedComponentIn (range f)ᶜ (t * Complex.I) from h).exists
  exact connectedComponentIn_subset _ _ ht

theorem notMem_of_down {f : ℝ → ℂ} {y : ℂ} (h : y ∈ downSet f) : y ∉ range f := by
  obtain ⟨t, ht⟩ := (show ∀ᶠ t : ℝ in atBot, y ∈ connectedComponentIn (range f)ᶜ (t * Complex.I) from h).exists
  exact connectedComponentIn_subset _ _ ht

/-! ### The data give a lens -/

theorem lens_of_data {f g : ℝ → ℂ} (h : Core f g) {z : ℂ} {d : Dt} (hd : Data f g z d) :
    ∃ l : Lens, l.incident (pas f) (pas g) ∧ (∀ w : Hs, l.liftMap w = d.F w) ∧ z ∈ points l.dom := by
  obtain ⟨⟨hR1, hR2⟩, ⟨hL1, hL2⟩⟩ := walls_of_data h hd
  have hs0 : d.s0 ∈ Icc (0 : ℝ) 1 := ⟨hd.s.1, hd.s.2.1.le.trans hd.s.2.2⟩
  have hs1 : d.s1 ∈ Icc (0 : ℝ) 1 := ⟨hd.s.1.trans hd.s.2.1.le, hd.s.2.2⟩
  have ht0 : d.t0 ∈ Icc (0 : ℝ) 1 := ⟨hd.t.1, hd.t.2.1.le.trans hd.t.2.2⟩
  have ht1 : d.t1 ∈ Icc (0 : ℝ) 1 := ⟨hd.t.1.trans hd.t.2.1.le, hd.t.2.2⟩
  set c : SphereMap := fun q => if hq : q ∈ closure half then d.c ⟨q, hq⟩ else q with hcdef
  have hck : ∀ p : Kh, c p.1 = d.c p := fun p => by rw [hcdef]; exact dite_eq_left p.2
  have hcw : ∀ w : Hs, c (pt w.1) = packed (d.F w) := fun w => (hck (kh w)).trans (hd.chart w)
  have hcc : ContinuousOn c (closure half) := by
    rw [continuousOn_iff_continuous_restrict]
    have e : (closure half).domRestrict c = d.c := funext hck
    rw [e]; exact d.c.continuous
  have hci : InjOn c (closure half) := fun p hp q hq he =>
    congrArg Subtype.val (hd.inj (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩)
      ((hck ⟨p, hp⟩).symm.trans (he.trans (hck ⟨q, hq⟩))))
  have hFi : Injective d.F := fun a b hab => by
    have h1 : d.c (kh a) = d.c (kh b) := by rw [hd.chart, hd.chart, hab]
    have h2 := congrArg Subtype.val (hd.inj h1)
    exact Subtype.ext (pt_inj h2)
  set V : Set ℂ := range d.F with hVd
  have hVimg : V = ext0 d.F '' H := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.1, w.2, ext0_eq _ w.2⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (ext0_eq _ hx).symm⟩
  have hextinj : InjOn (ext0 d.F) H := fun a ha b hb he => by
    rw [ext0_eq _ ha, ext0_eq _ hb] at he
    exact congrArg Subtype.val (hFi he)
  have hVo : IsOpen V := by
    rw [hVimg]
    exact QuantumZipper.CA.isOpen_image_of_injOn' isOpen_Hs hd.diff hextinj
  have : ConnectedSpace Hs := by
    have hH : IsConnected H :=
      ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩)
    exact isConnected_iff_connectedSpace.1 hH
  have hVc : IsConnected V := isConnected_range d.F.continuous
  set G : ℂ → ℂ := unpack ∘ c ∘ pt with hG
  have hGF : ∀ w : Hs, G w.1 = d.F w := fun w => by
    show unpack (c (pt w.1)) = _
    rw [hcw, IGBlueprint.Lib.N29_5.unpack_packed]
  have hGext : EqOn G (ext0 d.F) H := fun x hx => by
    rw [ext0_eq _ hx]; exact hGF ⟨x, hx⟩
  have hGd : DifferentiableOn ℂ G H := hd.diff.congr hGext
  -- values on the boundary
  have hbdry : ∀ x : ℝ, x ≠ 0 → ∃ w ∈ Diam, c (pt (x : ℂ)) = pt w := by
    intro x hx
    have hcx : c (pt (x : ℂ)) = d.c (kr x) := hck (kr x)
    rcases lt_or_gt_of_ne hx with hx | hx
    · obtain ⟨s, hs, he⟩ := hL1 x hx
      exact ⟨_, lineArc_mem ⟨ht0.1.trans_lt hs.1, hs.2.trans_le ht1.2⟩, hcx.trans he⟩
    · obtain ⟨s, hs, he⟩ := hR1 x hx
      exact ⟨_, lineArc_mem ⟨hs0.1.trans_lt hs.1, hs.2.trans_le hs1.2⟩, hcx.trans he⟩
  have hHbar : ∀ x ∈ closure H, 0 ≤ x.im := fun x hx =>
    closure_minimal (s := H) (t := {y : ℂ | 0 ≤ y.im}) (fun y (hy : 0 < y.im) => hy.le)
      (isClosed_le continuous_const Complex.continuous_im) hx
  set T : Set ℂ := closure H \ {0} with hTd
  have hmemT : ∀ x ∈ T, pt x ∈ closure half := fun x hx => N4_5.pt_mem_closure_half (hHbar x hx.1)
  have hval : ∀ x ∈ T, ∃ w ∈ Diam, c (pt x) = pt w := by
    intro x hx
    rcases (hHbar x hx.1).lt_or_eq with him | him
    · exact ⟨_, pk_mem _, hcw ⟨x, him⟩⟩
    · have hxr : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [← him])
      have hx0 : x.re ≠ 0 := fun h0 => hx.2 (show x = 0 by rw [hxr, h0]; simp)
      obtain ⟨w, hw, he⟩ := hbdry x.re hx0
      exact ⟨w, hw, hxr ▸ he⟩
  set v : ℂ → ℂ := fun x => value (c (pt x)) with hv
  have hvc : ∀ x ∈ T, c (pt x) = pt (v x) := fun x hx => by
    obtain ⟨w, -, he⟩ := hval x hx
    have : v x = w := by rw [hv]; show value (c (pt x)) = w; rw [he]; rfl
    rw [this, he]
  have hvD : ∀ x ∈ T, v x ∈ Diam := fun x hx => by
    obtain ⟨w, hw, he⟩ := hval x hx
    have : w = v x := pt_inj (he.symm.trans (hvc x hx))
    exact this ▸ hw
  have hGv : ∀ x ∈ T, G x = unpk (v x) := fun x hx => by
    show unpack (c (pt x)) = _
    rw [hvc x hx, unpack_eq (hvD x hx)]
  have hGc : ContinuousOn G T := by
    have h1 : ContinuousOn (fun x : ℂ => c (pt x)) T :=
      hcc.comp OnePoint.continuous_coe.continuousOn hmemT
    have h2 : ContinuousOn v T := by
      have : ContinuousOn (((↑) : ℂ → OnePoint ℂ) ∘ v) T := h1.congr fun x hx => (hvc x hx).symm
      exact (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 this
    exact (continuousOn_unpk.comp (t := Diam) h2 hvD).congr hGv
  have hGi : InjOn G T := by
    intro a ha b hb he
    rw [hGv a ha, hGv b hb] at he
    have h1 := congrArg pk he
    rw [pk_unpk (hvD a ha), pk_unpk (hvD b hb)] at h1
    exact pt_inj (hci (hmemT a ha) (hmemT b hb) ((hvc a ha).trans ((congrArg pt h1).trans (hvc b hb).symm)))
  have hHT : H ⊆ T := fun x hx => ⟨subset_closure hx, fun h0 => by
    have h1 : 0 < x.im := hx
    rw [show x = 0 from h0] at h1; simp at h1⟩
  obtain ⟨L, hL⟩ := exists_pairLift (g := G) (convex_halfSpace_im_gt 0) isOpen_Hs
    ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩ hHT sdiff_subset hGd hGc hGi
  set l : Lens := ⟨⟨V, hVo⟩, c, L⟩ with hld
  have hdom : points l.dom = V := rfl
  have hroom : l.room = packed '' V := rfl
  have hchalf : c '' half = packed '' V := by
    ext p
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, (hcw ⟨x, hx⟩).symm⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨pt w.1, ⟨w.1, w.2, rfl⟩, hcw w⟩
  have hcclos : c '' closure half = closure (packed '' V) := by
    rw [← hchalf]
    refine Subset.antisymm hcc.image_closure ?_
    exact closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn hcc).isClosed
  have hvalid : l.valid := by
    refine ⟨⟨N1_2.isRegion_half, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, hcc, ?_, ?_⟩
    · exact ⟨OnePoint.isOpenMap_coe _ hVo, hVc.image _ OnePoint.continuous_coe.continuousOn⟩
    · rintro _ ⟨x, hx, rfl⟩
      show pt (G x) ∈ pt '' V
      rw [hGF ⟨x, hx⟩]
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
      have he : G x = G y := pt_inj he
      rw [hGF ⟨x, hx⟩, hGF ⟨y, hy⟩] at he
      exact congrArg pt (congrArg Subtype.val (hFi he))
    · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨pt w.1, ⟨w.1, w.2, rfl⟩, ?_⟩
      show pt (G w.1) = _
      rw [hGF]
    · rintro _ ⟨x, hx, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt G x := (hGd.differentiableAt (isOpen_Hs.mem_nhds hx)).continuousAt
      show ContinuousAt ((pt ∘ unpack ∘ c) : Sph → Sph) ((x : ℂ) : OnePoint ℂ)
      rw [OnePoint.continuousAt_coe]
      exact OnePoint.continuous_coe.continuousAt.comp h1
    · intro x hx _
      have hx : x ∈ H := by
        obtain ⟨y, hy, he⟩ := hx
        exact OnePoint.coe_injective he ▸ hy
      exact hGd.differentiableAt (isOpen_Hs.mem_nhds hx)
    · rintro _ ⟨x, hx, rfl⟩
      show c (pt x) ∈ packed '' V
      rw [hcw ⟨x, hx⟩]
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    · rw [hroom, ← hcclos]
      exact hci.bijOn_image
    · exact hL
  -- the component
  have hzV : z ∈ V := ⟨d.u, hd.seed.2⟩
  have hzG : z ∈ Gap f g := ⟨hd.up, hd.down⟩
  have hoff : ∀ y ∈ V, y ∈ (range f)ᶜ ∧ y ∈ (range g)ᶜ := by
    rintro _ ⟨w, rfl⟩
    exact ⟨fun ⟨t, ht⟩ => (hd.off w t).1 ht.symm, fun ⟨t, ht⟩ => (hd.off w t).2 ht.symm⟩
  have hVG : V ⊆ Gap f g := by
    intro y hy
    have c1 : y ∈ connectedComponentIn (range f)ᶜ z :=
      hVc.isPreconnected.subset_connectedComponentIn hzV (fun a ha => (hoff a ha).1) hy
    have c2 : y ∈ connectedComponentIn (range g)ᶜ z :=
      hVc.isPreconnected.subset_connectedComponentIn hzV (fun a ha => (hoff a ha).2) hy
    refine ⟨?_, ?_⟩
    · filter_upwards [hd.up] with t ht
      rw [connectedComponentIn_eq ht]; exact c1
    · filter_upwards [hd.down] with t ht
      rw [connectedComponentIn_eq ht]; exact c2
  have hclV : closure V ∩ Gap f g ⊆ V := by
    rintro y ⟨hy, hyG⟩
    have h1 : packed y ∈ closure (packed '' V) := by
      have hpc : Continuous packed := by
        have : (packed : ℂ → Sph) = pt ∘ pk := rfl
        rw [this]; exact OnePoint.continuous_coe.comp continuous_pk
      exact image_closure_subset_closure_image hpc ⟨y, hy, rfl⟩
    rw [← hcclos] at h1
    obtain ⟨q, hq, he⟩ := h1
    have hyf : y ∉ range f := notMem_of_up hyG.1
    have hyg : y ∉ range g := notMem_of_down hyG.2
    have harc : ∀ (k : ℝ → ℂ), y ∉ range k → ∀ s ∈ Icc (0 : ℝ) 1, pt (lineArc k s) ≠ packed y := by
      intro k hk s hs he'
      have e1 : lineArc k s = pk y := pt_inj he'
      have h2 := mem_Ioo_of_Diam (f := k) hs (e1 ▸ pk_mem y)
      rw [lineArc_mid h2] at e1
      exact hk ⟨_, pk_injective e1⟩
    have hsI : Icc d.s0 d.s1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs0.1 hs1.2
    have htI : Icc d.t0 d.t1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht0.1 ht1.2
    obtain ⟨x, hx, rfl⟩ | hqb : q ∈ half ∨ q ∉ half := by
      by_cases hh : q ∈ half
      · exact Or.inl hh
      · exact Or.inr hh
    · rw [hcw ⟨x, hx⟩] at he
      exact ⟨_, packed_inj he⟩
    · exfalso
      have hqv : q ∈ insert pole ((fun x : ℝ => pt (x : ℂ)) '' univ) := by
        induction q using OnePoint.rec with
        | infty => exact Or.inl rfl
        | coe w =>
          have hw : w ∈ closure H := by
            have := (OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image H).symm
            exact this ▸ hq
          rcases (hHbar w hw).lt_or_eq with him | him
          · exact absurd ⟨w, him, rfl⟩ hqb
          · exact Or.inr ⟨w.re, mem_univ _, congrArg pt (Complex.ext (by simp) (by simp [← him]))⟩
      rcases hqv with rfl | ⟨x, -, rfl⟩
      · have h2 : c pole = d.c kp := hck kp
        rw [h2, hd.e1.1] at he
        exact harc f hyf _ hs1 he
      · have h2 : c (pt (x : ℂ)) = d.c (kr x) := hck (kr x)
        change c (pt (x : ℂ)) = packed y at he
        rw [h2] at he
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · obtain ⟨s, hs, e⟩ := hL1 x hx
          exact harc g hyg s (htI (Ioo_subset_Icc_self hs)) (e.symm.trans he)
        · rw [hd.e0.1] at he
          exact harc f hyf _ hs0 he
        · obtain ⟨s, hs, e⟩ := hR1 x hx
          exact harc f hyf s (hsI (Ioo_subset_Icc_self hs)) (e.symm.trans he)
  have hcomp : V = connectedComponentIn (Gap f g) z := by
    refine Subset.antisymm (hVc.isPreconnected.subset_connectedComponentIn hzV hVG) ?_
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hVo
      ⟨z, mem_connectedComponentIn hzG, hzV⟩ fun y hy => ?_
    exact hclV ⟨hy.1, connectedComponentIn_subset _ _ hy.2⟩
  refine ⟨l, ⟨hvalid, ⟨z, hzG, hcomp⟩, ?_⟩, hGF, hzV⟩
  -- the walls
  have hen : l.entry = pt (lineArc f d.s0) := (hck (kr 0)).trans hd.e0.1
  have hen' : l.entry = pt (lineArc g d.t0) := (hck (kr 0)).trans hd.e0.2
  have hex : l.exit = pt (lineArc f d.s1) := (hck kp).trans hd.e1.1
  have hex' : l.exit = pt (lineArc g d.t1) := (hck kp).trans hd.e1.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hen, hex]; exact (precedes_iff (a := pas f) h.lf hs0 hs1).2 hd.s.2.1.le
  · rw [hen', hex']; exact (precedes_iff (a := pas g) h.lg ht0 ht1).2 hd.t.2.1.le
  · rw [hen, hex]
    refine ((between_eq (a := pas f) h.lf hs0 hs1 hd.s.2.1).2).trans ?_
    show pt '' (lineArc f '' Ioo d.s0 d.s1) = c '' Side.right.physicalRay
    rw [right_ray]
    ext p
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      obtain ⟨x, hx, e⟩ := hR2 s hs
      exact ⟨_, ⟨x, hx, rfl⟩, (hck (kr x)).trans e⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨s, hs, e⟩ := hR1 x hx
      exact ⟨_, ⟨s, hs, rfl⟩, ((hck (kr x)).trans e).symm⟩
  · rw [hen', hex']
    refine ((between_eq (a := pas g) h.lg ht0 ht1 hd.t.2.1).2).trans ?_
    show pt '' (lineArc g '' Ioo d.t0 d.t1) = c '' Side.left.physicalRay
    rw [left_ray]
    ext p
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      obtain ⟨x, hx, e⟩ := hL2 s hs
      exact ⟨_, ⟨x, hx, rfl⟩, (hck (kr x)).trans e⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨s, hs, e⟩ := hL1 x hx
      exact ⟨_, ⟨s, hs, rfl⟩, ((hck (kr x)).trans e).symm⟩

/-! ### A lens gives data -/

theorem data_of_lens {f g : ℝ → ℂ} (h : Core f g) {z : ℂ} {l : Lens} (hl : l.incident (pas f) (pas g))
    {u : ℂ} (hu : u ∈ H) (h1 : u.im = 1) (hz : l.liftMap u = z) (hzd : z ∈ points l.dom) :
    ∃ d : Dt, Data f g z d := by
  have hv := hl.1
  obtain ⟨z0, -, hU⟩ := hl.2.1
  have hsub : points l.dom ⊆ Gap f g := by
    rw [hU]; exact connectedComponentIn_subset _ _
  obtain ⟨s0, s1, t0, t1, hc, hen, hex, -⟩ :=
    IGBlueprint.Lib.N40_4Fin.cell_of_incident (a := pas f) (c := pas g) h.lf h.lg h.lo hl
  have hen1 : l.entry = pt (lineArc f s0) := hen
  have hex1 : l.exit = pt (lineArc f s1) := hex
  have hop : lineArc f s0 = lineArc g t0 := hc.opening
  have hcl : lineArc f s1 = lineArc g t1 := hc.closing
  have hen2 : l.entry = pt (lineArc g t0) := hen1.trans (congrArg pt hop)
  have hex2 : l.exit = pt (lineArc g t1) := hex1.trans (congrArg pt hcl)
  have hR := hl.2.2.2.2.1
  have hL := hl.2.2.2.2.2
  rw [hen1, hex1] at hR
  rw [hen2, hex2] at hL
  have hR' : pt '' (lineArc f '' Ioo s0 s1) = bank l.chart .right :=
    ((between_eq (a := pas f) h.lf hc.s0I hc.s1I hc.slt).2).symm.trans hR
  have hL' : pt '' (lineArc g '' Ioo t0 t1) = bank l.chart .left :=
    ((between_eq (a := pas g) h.lg hc.t0I hc.t1I hc.tlt).2).symm.trans hL
  have hright : ∀ x : ℝ, 0 < x → ∃ s ∈ Ioo s0 s1, l.chart (pt (x : ℂ)) = pt (lineArc f s) := by
    intro x hx
    have : l.chart (pt (x : ℂ)) ∈ bank l.chart .right :=
      ⟨pt (x : ℂ), by rw [right_ray]; exact ⟨x, hx, rfl⟩, rfl⟩
    rw [← hR'] at this
    obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := this
    exact ⟨s, hs, he.symm⟩
  have hleft : ∀ x : ℝ, x < 0 → ∃ s ∈ Ioo t0 t1, l.chart (pt (x : ℂ)) = pt (lineArc g s) := by
    intro x hx
    have : l.chart (pt (x : ℂ)) ∈ bank l.chart .left :=
      ⟨pt (x : ℂ), by rw [left_ray]; exact ⟨x, hx, rfl⟩, rfl⟩
    rw [← hL'] at this
    obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := this
    exact ⟨s, hs, he.symm⟩
  have hdiff := (liftMap_diff hv).1
  let F : C(Hs, ℂ) := ⟨fun w => l.liftMap w.1, hdiff.continuousOn.domRestrict⟩
  let c : C(Kh, Sph) := ⟨fun q => l.chart q.1, hv.2.2.1.domRestrict⟩
  let τ : ℚ → ℝ := fun q => if hq : (0 : ℝ) < q then Classical.choose (hright q hq) else 0
  let σ : ℚ → ℝ := fun q => if hq : (q : ℝ) < 0 then Classical.choose (hleft q hq) else 0
  have hchart : ∀ w : Hs, l.chart (pt w.1) = packed (l.liftMap w.1) := by
    intro w
    obtain ⟨y, -, he⟩ := hv.2.1 (show pt w.1 ∈ half from ⟨w.1, w.2, rfl⟩)
    show l.chart (pt w.1) = packed (unpack (l.chart (pt w.1)))
    rw [← he, IGBlueprint.Lib.N29_5.unpack_packed]
  have hF : ∀ w : Hs, F w ∈ Gap f g := fun w => hsub ((liftMap_diff hv).2.2.1 w.2)
  refine ⟨((F, c), (s0, s1, t0, t1), (τ, σ), ⟨u, hu⟩), ?_⟩
  refine ⟨?_, hchart, ?_, ?_, ⟨hc.s0I.1, hc.slt, hc.s1I.2⟩, ⟨hc.t0I.1, hc.tlt, hc.t1I.2⟩, ⟨hen1, hen2⟩,
    ⟨hex1, hex2⟩, ?_, ?_, ⟨h1, hz⟩, (hsub hzd).1, (hsub hzd).2⟩
  · refine hdiff.congr fun x hx => ?_
    exact ext0_eq _ hx
  · intro a b hab
    exact Subtype.ext (hv.2.2.2.1.injOn a.2 b.2 hab)
  · intro w t
    constructor
    · intro he
      exact notMem_of_up (hF w).1 ⟨t, he.symm⟩
    · intro he
      exact notMem_of_down (hF w).2 ⟨t, he.symm⟩
  · intro q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have e : τ q = Classical.choose (hright q hq') := dite_eq_left hq'
    have hs := Classical.choose_spec (hright q hq')
    show τ q ∈ Icc s0 s1 ∧ l.chart (pt (((q : ℝ)) : ℂ)) = pt (lineArc f (τ q))
    rw [e]
    exact ⟨Ioo_subset_Icc_self hs.1, hs.2⟩
  · intro q hq
    have hq' : (q : ℝ) < 0 := by exact_mod_cast hq
    have e : σ q = Classical.choose (hleft q hq') := dite_eq_left hq'
    have hs := Classical.choose_spec (hleft q hq')
    show σ q ∈ Icc t0 t1 ∧ l.chart (pt (((q : ℝ)) : ℂ)) = pt (lineArc g (σ q))
    rw [e]
    exact ⟨Ioo_subset_Icc_self hs.1, hs.2⟩

/-! ### Uniqueness at height one -/

theorem lens_eq {f g : ℝ → ℂ} (h : Core f g) {z : ℂ} {l l' : Lens} (hl : l.incident (pas f) (pas g))
    (hl' : l'.incident (pas f) (pas g)) (hz : z ∈ points l.dom) (hz' : z ∈ points l'.dom) {u u' : ℂ}
    (hu : u ∈ H) (hu' : u' ∈ H) (h1 : u.im = 1) (h1' : u'.im = 1) (e : l.liftMap u = z) (e' : l'.liftMap u' = z) :
    EqOn l.chart l'.chart (closure half) := by
  have comp : ∀ m : Lens, m.incident (pas f) (pas g) → z ∈ points m.dom →
      points m.dom = connectedComponentIn (Gap f g) z := by
    intro m hm hzm
    obtain ⟨z0, -, hU⟩ := hm.2.1
    rw [hU] at hzm ⊢
    exact connectedComponentIn_eq hzm
  have hdom : points l.dom = points l'.dom := (comp l hl hz).trans (comp l' hl' hz').symm
  obtain ⟨s0, s1, t0, t1, hc, hen, hex, hroom⟩ :=
    IGBlueprint.Lib.N40_4Fin.cell_of_incident (a := pas f) (c := pas g) h.lf h.lg h.lo hl
  obtain ⟨s0', s1', t0', t1', hc', hen', hex', hroom'⟩ :=
    IGBlueprint.Lib.N40_4Fin.cell_of_incident (a := pas f) (c := pas g) h.lf h.lg h.lo hl'
  have hr : l.room = pt '' InteractingSLE.WangWu.jordanIn (loop f g s0 s1 t0 t1) := hroom
  have hr' : l'.room = pt '' InteractingSLE.WangWu.jordanIn (loop f g s0' s1' t0' t1') := hroom'
  have hrr : l.room = l'.room := by
    show packed '' points l.dom = packed '' points l'.dom
    rw [hdom]
  have hj : InteractingSLE.WangWu.jordanIn (loop f g s0 s1 t0 t1) =
      InteractingSLE.WangWu.jordanIn (loop f g s0' s1' t0' t1') :=
    (image_injective.2 pt_inj) (hr.symm.trans (hrr.trans hr'))
  have m0 : s0 ∈ Icc s0' s1' :=
    hc'.mem_times h.lf h.lf h.lg (Below.refl _) h.lo hc'.s0I hc'.s1I hc'.slt rfl rfl hc.s0I
      (hj ▸ hc.loop_closure h.lf h.lg hc.open_mem)
  have m1 : s1 ∈ Icc s0' s1' :=
    hc'.mem_times h.lf h.lf h.lg (Below.refl _) h.lo hc'.s0I hc'.s1I hc'.slt rfl rfl hc.s1I
      (hj ▸ hc.loop_closure h.lf h.lg hc.close_mem)
  obtain ⟨e0, e1, e2, e3⟩ := hc.eq_of_overlap h.lg hc' (m0.1.trans_lt hc.slt) (hc.slt.trans_le m1.2)
  have h0 : l.entry = l'.entry := by
    have a1 : l.entry = pt (lineArc f s0) := hen
    have a2 : l'.entry = pt (lineArc f s0') := hen'
    rw [a1, a2, e0]
  have h01 : l.exit = l'.exit := by
    have a1 : l.exit = pt (lineArc f s1) := hex
    have a2 : l'.exit = pt (lineArc f s1') := hex'
    rw [a1, a2, e1]
  have hR : bank l.chart .right = bank l'.chart .right :=
    hl.2.2.2.2.1.symm.trans (by rw [h0, h01]; exact hl'.2.2.2.2.1)
  have hL : bank l.chart .left = bank l'.chart .left :=
    hl.2.2.2.2.2.symm.trans (by rw [h0, h01]; exact hl'.2.2.2.2.2)
  exact chart_eq_im hl.1 hl'.1 hdom h0 h01 hR hL hu hu' h1 h1' (e.trans e'.symm)

/-! ### From the passages of the pair to the lines of a witness -/

/-- The translate `k` of a line. -/
def dkk (k : ℤ) (f : C(ℝ, ℂ)) : C(ℝ, ℂ) := ⟨deck k ∘ f, by
  have h : Continuous (deck k) := by unfold deck; fun_prop
  exact h.comp f.continuous⟩

@[simp] theorem coe_dkk (k : ℤ) (f : C(ℝ, ℂ)) : (dkk k f : ℝ → ℂ) = deck k ∘ f := rfl

theorem meas_dkk (k : ℤ) : Measurable (dkk k) := by
  have h : Continuous (deck k) := by unfold deck; fun_prop
  have h2 : Continuous fun f : C(ℝ, ℂ) => (⟨deck k, h⟩ : C(ℂ, ℂ)).comp f := ContinuousMap.continuous_postcomp _
  exact h2.measurable

/-- The two lines at the translate `k`. -/
def lineF (e : Exp) (j : Bool) (k : ℤ) (w : Wt) : C(ℝ, ℂ) := if e.side j then dkk k w.1.1 else dkk k w.1.2
def lineG (e : Exp) (j : Bool) (k : ℤ) (w : Wt) : C(ℝ, ℂ) := if e.side j then dkk k w.1.2 else dkk (k + 1) w.1.1

theorem core_line {x : DirectedPair} {w : Wt} (hw : Wit x w) (e : Exp) (j : Bool) (k : ℤ) :
    Core (lineF e j k w) (lineG e j k w) := by
  have h : Core w.1.1 w.1.2 := hw.2.2.2
  cases hs : e.side j
  · have a : lineF e j k w = dkk k w.1.2 := by simp [lineF, hs]
    have b : lineG e j k w = dkk (k + 1) w.1.1 := by simp [lineG, hs]
    have h1 : Core w.1.2 (deck 1 ∘ w.1.1) := ⟨h.lg, proper_deck h.lf 1, h.hi, below_trans h.lf h.lg h.lo 1, h.n2,
      fun s t hst hsub => h.n1 s t hst ((sub_trans 1).1 hsub)⟩
    have h2 := h1.trans k
    rw [deck_comp] at h2
    rw [a, b]; exact h2
  · have a : lineF e j k w = dkk k w.1.1 := by simp [lineF, hs]
    have b : lineG e j k w = dkk k w.1.2 := by simp [lineG, hs]
    rw [a, b]; exact h.trans k

/-- Only one translate has the point in its gap. -/
theorem line_one {x : DirectedPair} {w : Wt} (hw : Wit x w) (e : Exp) (j : Bool) {k k' : ℤ} {z : ℂ}
    (h1 : z ∈ Gap (lineF e j k w) (lineG e j k w)) (h2 : z ∈ Gap (lineF e j k' w) (lineG e j k' w)) : k = k' := by
  have h : Core w.1.1 w.1.2 := hw.2.2.2
  have key : ∀ n : ℤ, z ∈ Gap (lineF e j n w) (lineG e j n w) →
      z ∈ upSet (deck n ∘ w.1.1) ∩ downSet (deck (n + 1) ∘ w.1.1) := by
    intro n hn
    cases hs : e.side j
    · have a : lineF e j n w = dkk n w.1.2 := by simp [lineF, hs]
      have b : lineG e j n w = dkk (n + 1) w.1.1 := by simp [lineG, hs]
      rw [a, b] at hn
      exact (IGBlueprint.Lib.N78_Mxl.gap_strip h n).2 hn
    · have a : lineF e j n w = dkk n w.1.1 := by simp [lineF, hs]
      have b : lineG e j n w = dkk n w.1.2 := by simp [lineG, hs]
      rw [a, b] at hn
      exact (IGBlueprint.Lib.N78_Mxl.gap_strip h n).1 hn
  exact IGBlueprint.Lib.N78_Mxl.strip_one h.lf (h.lo.trans h.hi) (key k h1).1 (key k h1).2 (key k' h2).1 (key k' h2).2

theorem dom_gap {l : Lens} {f g : ℝ → ℂ} (hl : l.incident (pas f) (pas g)) : points l.dom ⊆ Gap f g := by
  obtain ⟨q, -, hq⟩ := hl.2.1
  rw [hq]; exact connectedComponentIn_subset _ _

theorem incident_congr {a c a' c' : Passage} (ha : ProperLine a'.pos) (hc : ProperLine c'.pos) (o o' : ℝ ≃o ℝ)
    (h : a.pos = a'.pos ∘ o) (h' : c.pos = c'.pos ∘ o') (l : Lens) : l.incident a c ↔ l.incident a' c' := by
  have e1 : a.gapRegion c = a'.gapRegion c' := by
    show upSet a.pos ∩ downSet c.pos = upSet a'.pos ∩ downSet c'.pos
    rw [h, h', up_congr (range_time a'.pos o), down_congr (range_time c'.pos o')]
  unfold Lens.incident
  rw [e1, packed_time (a := a') (b := a) ha o h, packed_time (a := c') (b := c) hc o' h']

theorem lensProp_iff {x : DirectedPair} {w : Wt} (hw : Wit x w) (e : Exp) (j : Bool) (l : Lens) :
    lensProp e x j l ↔ ∃ k : ℤ, l.incident (pas (lineF e j k w)) (pas (lineG e j k w)) ∧
      (∃ u ∈ H, u.im = 1 ∧ l.liftMap u = e.logSeed j) ∧ e.logSeed j ∈ points l.dom := by
  obtain ⟨-, o, o', ha, hb⟩ := good_of_wit hw
  rw [IGBlueprint.Lib.N78_Mxl.lensProp_iff_at]
  refine exists_congr fun k => ?_
  have hc := core_line hw e j k
  unfold IGBlueprint.Lib.N78_Mxl.LensAt
  refine and_congr_left' ?_
  cases hs : e.side j
  · have a : lineF e j k w = dkk k w.1.2 := by simp [lineF, hs]
    have b : lineG e j k w = dkk (k + 1) w.1.1 := by simp [lineG, hs]
    rw [a, b] at hc ⊢
    simp only [Bool.false_eq_true, if_false]
    refine incident_congr (a' := pas (dkk k w.1.2)) (c' := pas (dkk (k + 1) w.1.1)) hc.lf hc.lg o' o ?_ ?_ l
    · show deck k ∘ (liftB x).pos = (deck k ∘ w.1.2) ∘ o'
      rw [hb]; rfl
    · show deck (k + 1) ∘ (liftA x).pos = (deck (k + 1) ∘ w.1.1) ∘ o
      rw [ha]; rfl
  · have a : lineF e j k w = dkk k w.1.1 := by simp [lineF, hs]
    have b : lineG e j k w = dkk k w.1.2 := by simp [lineG, hs]
    rw [a, b] at hc ⊢
    simp only [if_true]
    refine incident_congr (a' := pas (dkk k w.1.1)) (c' := pas (dkk k w.1.2)) hc.lf hc.lg o o' ?_ ?_ l
    · show deck k ∘ (liftA x).pos = (deck k ∘ w.1.1) ∘ o
      rw [ha]; rfl
    · show deck k ∘ (liftB x).pos = (deck k ∘ w.1.2) ∘ o'
      rw [hb]; rfl

theorem exists_lens_iff {x : DirectedPair} {w : Wt} (hw : Wit x w) (e : Exp) (j : Bool) :
    (∃ l, lensProp e x j l) ↔ ∃ d : Dt, ∃ k : ℤ, Data (lineF e j k w) (lineG e j k w) (e.logSeed j) d := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨k, hi, ⟨u, hu, h1, hz⟩, hzd⟩ := (lensProp_iff hw e j l).1 hl
    obtain ⟨d, hd⟩ := data_of_lens (core_line hw e j k) hi hu h1 hz hzd
    exact ⟨d, k, hd⟩
  · rintro ⟨d, k, hd⟩
    obtain ⟨l, hi, hlift, hzd⟩ := lens_of_data (core_line hw e j k) hd
    exact ⟨l, (lensProp_iff hw e j l).2 ⟨k, hi, ⟨d.u.1, d.u.2, hd.seed.1, (hlift d.u).trans hd.seed.2⟩, hzd⟩⟩

/-- The chosen lens lies at the translate of the data. -/
theorem lensOf_at {x : DirectedPair} {w : Wt} (hw : Wit x w) {e : Exp} {j : Bool} {d : Dt} {k : ℤ}
    (hd : Data (lineF e j k w) (lineG e j k w) (e.logSeed j) d) :
    (lensOf e x j).incident (pas (lineF e j k w)) (pas (lineG e j k w)) ∧
      (∃ u ∈ H, u.im = 1 ∧ (lensOf e x j).liftMap u = e.logSeed j) ∧ e.logSeed j ∈ points (lensOf e x j).dom := by
  have hL : lensProp e x j (lensOf e x j) := Classical.epsilon_spec ((exists_lens_iff hw e j).2 ⟨d, k, hd⟩)
  obtain ⟨k', hi, h2, h3⟩ := (lensProp_iff hw e j _).1 hL
  obtain rfl := line_one hw e j (dom_gap hi h3) ⟨hd.up, hd.down⟩
  exact ⟨hi, h2, h3⟩

theorem chartSeed_eq {x : DirectedPair} {w : Wt} (hw : Wit x w) {e : Exp} {j : Bool} {d : Dt} {k : ℤ}
    (hd : Data (lineF e j k w) (lineG e j k w) (e.logSeed j) d) : chartSeed e x j = d.u.1 := by
  obtain ⟨l', hi', hlift, hz'⟩ := lens_of_data (core_line hw e j k) hd
  obtain ⟨hi, ⟨u, hu, h1, hz⟩, hzd⟩ := lensOf_at hw hd
  have heq := lens_eq (core_line hw e j k) hi hi' hzd hz' hu d.u.2 h1 hd.seed.1 hz
    ((hlift d.u).trans hd.seed.2)
  have hlm : (lensOf e x j).liftMap d.u.1 = e.logSeed j := by
    have : (lensOf e x j).liftMap d.u.1 = l'.liftMap d.u.1 := by
      show unpack ((lensOf e x j).chart (pt d.u.1)) = unpack (l'.chart (pt d.u.1))
      rw [heq (subset_closure ⟨_, d.u.2, rfl⟩)]
    rw [this, hlift, hd.seed.2]
  have hcs : chartSeed e x j ∈ H ∧ (lensOf e x j).liftMap (chartSeed e x j) = e.logSeed j :=
    Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j) ⟨d.u.1, d.u.2, hlm⟩
  exact (liftMap_diff hi.1).2.1 hcs.1 d.u.2 (hcs.2.trans hlm.symm)

/-! ### The graph of the data is measurable -/

theorem meas_lineF (e : Exp) (j : Bool) (k : ℤ) : Measurable (lineF e j k) := by
  cases hs : e.side j
  · have a : lineF e j k = fun w => dkk k w.1.2 := by funext w; simp [lineF, hs]
    rw [a]; exact (meas_dkk k).comp measurable_fst.snd
  · have a : lineF e j k = fun w => dkk k w.1.1 := by funext w; simp [lineF, hs]
    rw [a]; exact (meas_dkk k).comp measurable_fst.fst

theorem meas_lineG (e : Exp) (j : Bool) (k : ℤ) : Measurable (lineG e j k) := by
  cases hs : e.side j
  · have a : lineG e j k = fun w => dkk (k + 1) w.1.1 := by funext w; simp [lineG, hs]
    rw [a]; exact (meas_dkk (k + 1)).comp measurable_fst.fst
  · have a : lineG e j k = fun w => dkk k w.1.2 := by funext w; simp [lineG, hs]
    rw [a]; exact (meas_dkk k).comp measurable_fst.snd

theorem meas_lineArc {Ω : Type} [MeasurableSpace Ω] {F : Ω → C(ℝ, ℂ)} (hF : Measurable F) {s : Ω → ℝ}
    (hs : Measurable s) : Measurable fun ω => lineArc (F ω) (s ω) := by
  have hlt : Measurable fun ω => lt (s ω) := by
    unfold lt; exact Real.measurable_log.comp (hs.div (measurable_const.sub hs))
  have hev : Measurable fun ω => F ω (lt (s ω)) :=
    (continuous_eval.measurable : Measurable fun q : C(ℝ, ℂ) × ℝ => q.1 q.2).comp (hF.prodMk hlt)
  unfold lineArc
  exact Measurable.ite (measurableSet_le hs measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_const hs) measurable_const (continuous_pk.measurable.comp hev))

theorem meas_eqS {Ω : Type} [MeasurableSpace Ω] {a b : Ω → Sph} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {ω | a ω = b ω} :=
  (ha.prodMk hb) (isClosed_diagonal (X := Sph)).measurableSet

theorem isClosed_chart : IsClosed {d : C(Hs, ℂ) × C(Kh, Sph) | ∀ w : Hs, d.2 (kh w) = packed (d.1 w)} := by
  have hp : Continuous packed := by
    have : (packed : ℂ → Sph) = pt ∘ pk := rfl
    rw [this]; exact OnePoint.continuous_coe.comp continuous_pk
  rw [setOf_forall]
  exact isClosed_iInter fun w => isClosed_eq ((continuous_eval_const (kh w)).comp continuous_snd)
    (hp.comp ((continuous_eval_const w).comp continuous_fst))

theorem meas_injective : MeasurableSet {c : C(Kh, Sph) | Injective c} := by
  let Y := {q : Kh × Kh // q.1 ≠ q.2}
  have : LocallyCompactSpace Y :=
    (isOpen_ne_fun continuous_fst continuous_snd).isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology Y := by
    have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
    have k : SecondCountableTopology Kh := TopologicalSpace.Subtype.secondCountableTopology _
    have k2 : SecondCountableTopology (Kh × Kh) := TopologicalSpace.instSecondCountableTopologyProd
    exact TopologicalSpace.Subtype.secondCountableTopology _
  have hS : IsClosed {q : C(Kh, Sph) × Y | q.1 q.2.1.1 = q.1 q.2.1.2} :=
    isClosed_eq (continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp
        continuous_snd))))
      (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp
        continuous_snd))))
  have e : {c : C(Kh, Sph) | Injective c} = {c | ∃ y : Y, (c, y) ∈ {q : C(Kh, Sph) × Y | q.1 q.2.1.1 = q.1 q.2.1.2}}ᶜ := by
    ext c
    constructor
    · rintro h ⟨⟨⟨a, b⟩, hab⟩, he⟩
      exact hab (h he)
    · intro h a b he
      by_contra hab
      exact h ⟨⟨(a, b), hab⟩, he⟩
  rw [e]
  exact (measurableSet_setOfPred.2 (meas_ex hS)).compl

theorem meas_off : MeasurableSet {q : C(Hs, ℂ) × C(ℝ, ℂ) × C(ℝ, ℂ) |
    ∀ w : Hs, ∀ t : ℝ, q.1 w ≠ q.2.1 t ∧ q.1 w ≠ q.2.2 t} := by
  have h1 : Continuous fun q : (C(Hs, ℂ) × C(ℝ, ℂ) × C(ℝ, ℂ)) × (Hs × ℝ) => q.1.1 q.2.1 :=
    continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd.fst)
  have h2 : Continuous fun q : (C(Hs, ℂ) × C(ℝ, ℂ) × C(ℝ, ℂ)) × (Hs × ℝ) => q.1.2.1 q.2.2 :=
    continuous_eval.comp (continuous_fst.snd.fst.prodMk continuous_snd.snd)
  have h3 : Continuous fun q : (C(Hs, ℂ) × C(ℝ, ℂ) × C(ℝ, ℂ)) × (Hs × ℝ) => q.1.2.2 q.2.2 :=
    continuous_eval.comp (continuous_fst.snd.snd.prodMk continuous_snd.snd)
  have hS := (isClosed_eq h1 h2).union (isClosed_eq h1 h3)
  have e : {q : C(Hs, ℂ) × C(ℝ, ℂ) × C(ℝ, ℂ) | ∀ w : Hs, ∀ t : ℝ, q.1 w ≠ q.2.1 t ∧ q.1 w ≠ q.2.2 t} =
      {q | ∃ y : Hs × ℝ, (q, y) ∈ {q : (C(Hs, ℂ) × C(ℝ, ℂ) × C(ℝ, ℂ)) × (Hs × ℝ) | q.1.1 q.2.1 = q.1.2.1 q.2.2} ∪
        {q | q.1.1 q.2.1 = q.1.2.2 q.2.2}}ᶜ := by
    ext q
    constructor
    · rintro h ⟨⟨w, t⟩, he | he⟩
      · exact (h w t).1 he
      · exact (h w t).2 he
    · intro h w t
      exact ⟨fun he => h ⟨(w, t), Or.inl he⟩, fun he => h ⟨(w, t), Or.inr he⟩⟩
  rw [e]
  exact (measurableSet_setOfPred.2 (meas_ex hS)).compl

/-- The graph at the translate `k`. -/
def GraphAt (e : Exp) (j : Bool) (k : ℤ) : Set (DirectedPair × Wt × Dt) :=
  {p | Wit p.1 p.2.1 ∧ Data (lineF e j k p.2.1) (lineG e j k p.2.1) (e.logSeed j) p.2.2}

theorem meas_graphAt (e : Exp) (j : Bool) (k : ℤ) : MeasurableSet (GraphAt e j k) := by
  set z := e.logSeed j with hzd
  have hw : Measurable fun p : DirectedPair × Wt × Dt => p.2.1 := measurable_snd.fst
  have hd : Measurable fun p : DirectedPair × Wt × Dt => p.2.2 := measurable_snd.snd
  have hf : Measurable fun p : DirectedPair × Wt × Dt => lineF e j k p.2.1 := (meas_lineF e j k).comp hw
  have hg : Measurable fun p : DirectedPair × Wt × Dt => lineG e j k p.2.1 := (meas_lineG e j k).comp hw
  have hF : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.F := hd.fst.fst
  have hc : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.c := hd.fst.snd
  have hs0 : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.s0 := hd.snd.fst.fst
  have hs1 : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.s1 := hd.snd.fst.snd.fst
  have ht0 : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.t0 := hd.snd.fst.snd.snd.fst
  have ht1 : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.t1 := hd.snd.fst.snd.snd.snd
  have hτ : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.τ := hd.snd.snd.fst.fst
  have hσ : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.σ := hd.snd.snd.fst.snd
  have hu : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.u := hd.snd.snd.snd
  have hck : ∀ x : ℝ, Measurable fun p : DirectedPair × Wt × Dt => p.2.2.c (kr x) := fun x =>
    (continuous_eval_const (F := C(Kh, Sph)) (kr x)).measurable.comp hc
  have hckp : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.c kp :=
    (continuous_eval_const (F := C(Kh, Sph)) kp).measurable.comp hc
  have hpt : Measurable pt := OnePoint.continuous_coe.measurable
  have hFu : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.F p.2.2.u :=
    (continuous_eval.measurable : Measurable fun q : C(Hs, ℂ) × Hs => q.1 q.2).comp (hF.prodMk hu)
  have m1 : MeasurableSet {p : DirectedPair × Wt × Dt | Wit p.1 p.2.1} := meas_wit measurable_fst hw
  have m2 := meas_up hf (z := fun _ => z) measurable_const
  have m3 := meas_down hg (z := fun _ => z) measurable_const
  have m4 : MeasurableSet {p : DirectedPair × Wt × Dt | DifferentiableOn ℂ (ext0 p.2.2.F) H} :=
    hF isClosed_diff.measurableSet
  have m5 : MeasurableSet {p : DirectedPair × Wt × Dt | ∀ w : Hs, p.2.2.c (kh w) = packed (p.2.2.F w)} :=
    (hF.prodMk hc) isClosed_chart.measurableSet
  have m6 : MeasurableSet {p : DirectedPair × Wt × Dt | Injective p.2.2.c} := hc meas_injective
  have m7 : MeasurableSet {p : DirectedPair × Wt × Dt | ∀ w : Hs, ∀ t : ℝ,
      p.2.2.F w ≠ lineF e j k p.2.1 t ∧ p.2.2.F w ≠ lineG e j k p.2.1 t} :=
    (hF.prodMk (hf.prodMk hg)) meas_off
  have m8 : MeasurableSet {p : DirectedPair × Wt × Dt | 0 ≤ p.2.2.s0 ∧ p.2.2.s0 < p.2.2.s1 ∧ p.2.2.s1 ≤ 1} :=
    (measurableSet_le measurable_const hs0).inter ((measurableSet_lt hs0 hs1).inter
      (measurableSet_le hs1 measurable_const))
  have m9 : MeasurableSet {p : DirectedPair × Wt × Dt | 0 ≤ p.2.2.t0 ∧ p.2.2.t0 < p.2.2.t1 ∧ p.2.2.t1 ≤ 1} :=
    (measurableSet_le measurable_const ht0).inter ((measurableSet_lt ht0 ht1).inter
      (measurableSet_le ht1 measurable_const))
  have m10 : MeasurableSet {p : DirectedPair × Wt × Dt |
      p.2.2.c (kr 0) = pt (lineArc (lineF e j k p.2.1) p.2.2.s0) ∧
      p.2.2.c (kr 0) = pt (lineArc (lineG e j k p.2.1) p.2.2.t0)} :=
    (meas_eqS (hck 0) (hpt.comp (meas_lineArc hf hs0))).inter (meas_eqS (hck 0) (hpt.comp (meas_lineArc hg ht0)))
  have m11 : MeasurableSet {p : DirectedPair × Wt × Dt |
      p.2.2.c kp = pt (lineArc (lineF e j k p.2.1) p.2.2.s1) ∧
      p.2.2.c kp = pt (lineArc (lineG e j k p.2.1) p.2.2.t1)} :=
    (meas_eqS hckp (hpt.comp (meas_lineArc hf hs1))).inter (meas_eqS hckp (hpt.comp (meas_lineArc hg ht1)))
  have m12 : MeasurableSet {p : DirectedPair × Wt × Dt | ∀ q : ℚ, 0 < q →
      p.2.2.τ q ∈ Icc p.2.2.s0 p.2.2.s1 ∧ p.2.2.c (kr q) = pt (lineArc (lineF e j k p.2.1) (p.2.2.τ q))} := by
    rw [setOf_forall]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : 0 < q
    · simp only [hq, forall_const]
      have hτq : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.τ q := (measurable_pi_apply q).comp hτ
      exact ((measurableSet_le hs0 hτq).inter (measurableSet_le hτq hs1)).inter
        (meas_eqS (hck q) (hpt.comp (meas_lineArc hf hτq)))
    · simp [hq]
  have m13 : MeasurableSet {p : DirectedPair × Wt × Dt | ∀ q : ℚ, q < 0 →
      p.2.2.σ q ∈ Icc p.2.2.t0 p.2.2.t1 ∧ p.2.2.c (kr q) = pt (lineArc (lineG e j k p.2.1) (p.2.2.σ q))} := by
    rw [setOf_forall]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : q < 0
    · simp only [hq, forall_const]
      have hσq : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.σ q := (measurable_pi_apply q).comp hσ
      exact ((measurableSet_le ht0 hσq).inter (measurableSet_le hσq ht1)).inter
        (meas_eqS (hck q) (hpt.comp (meas_lineArc hg hσq)))
    · simp [hq]
  have m14 : MeasurableSet {p : DirectedPair × Wt × Dt | p.2.2.u.1.im = 1 ∧ p.2.2.F p.2.2.u = z} :=
    (measurableSet_eq_fun (Complex.measurable_im.comp (measurable_subtype_coe.comp hu)) measurable_const).inter
      (measurableSet_eq_fun hFu measurable_const)
  have key : GraphAt e j k = {p : DirectedPair × Wt × Dt | Wit p.1 p.2.1} ∩
      ({p | ProperLine (lineF e j k p.2.1) ∧ z ∈ upSet (lineF e j k p.2.1)} ∩
      ({p | ProperLine (lineG e j k p.2.1) ∧ z ∈ downSet (lineG e j k p.2.1)} ∩
      ({p | DifferentiableOn ℂ (ext0 p.2.2.F) H} ∩
      ({p | ∀ w : Hs, p.2.2.c (kh w) = packed (p.2.2.F w)} ∩
      ({p | Injective p.2.2.c} ∩
      ({p | ∀ w : Hs, ∀ t : ℝ, p.2.2.F w ≠ lineF e j k p.2.1 t ∧ p.2.2.F w ≠ lineG e j k p.2.1 t} ∩
      ({p | 0 ≤ p.2.2.s0 ∧ p.2.2.s0 < p.2.2.s1 ∧ p.2.2.s1 ≤ 1} ∩
      ({p | 0 ≤ p.2.2.t0 ∧ p.2.2.t0 < p.2.2.t1 ∧ p.2.2.t1 ≤ 1} ∩
      ({p | p.2.2.c (kr 0) = pt (lineArc (lineF e j k p.2.1) p.2.2.s0) ∧
          p.2.2.c (kr 0) = pt (lineArc (lineG e j k p.2.1) p.2.2.t0)} ∩
      ({p | p.2.2.c kp = pt (lineArc (lineF e j k p.2.1) p.2.2.s1) ∧
          p.2.2.c kp = pt (lineArc (lineG e j k p.2.1) p.2.2.t1)} ∩
      ({p | ∀ q : ℚ, 0 < q → p.2.2.τ q ∈ Icc p.2.2.s0 p.2.2.s1 ∧
          p.2.2.c (kr q) = pt (lineArc (lineF e j k p.2.1) (p.2.2.τ q))} ∩
      ({p | ∀ q : ℚ, q < 0 → p.2.2.σ q ∈ Icc p.2.2.t0 p.2.2.t1 ∧
          p.2.2.c (kr q) = pt (lineArc (lineG e j k p.2.1) (p.2.2.σ q))} ∩
      {p | p.2.2.u.1.im = 1 ∧ p.2.2.F p.2.2.u = z})))))))))))) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      have hcl := core_line h1 e j k
      exact ⟨h1, ⟨hcl.lf, h2.up⟩, ⟨hcl.lg, h2.down⟩, h2.diff, h2.chart, h2.inj, h2.off, h2.s, h2.t, h2.e0,
        h2.e1, h2.right, h2.left, h2.seed⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
      exact ⟨h1, ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h2.2, h3.2⟩⟩
  rw [key]
  exact m1.inter (m2.inter (m3.inter (m4.inter (m5.inter (m6.inter (m7.inter (m8.inter (m9.inter
    (m10.inter (m11.inter (m12.inter (m13.inter m14))))))))))))

def Graph (e : Exp) (j : Bool) : Set (DirectedPair × Wt × Dt) :=
  {p | Wit p.1 p.2.1 ∧ ∃ k : ℤ, Data (lineF e j k p.2.1) (lineG e j k p.2.1) (e.logSeed j) p.2.2}

theorem meas_graph (e : Exp) (j : Bool) : MeasurableSet (Graph e j) := by
  have h : Graph e j = ⋃ k : ℤ, GraphAt e j k := by
    ext p
    rw [mem_iUnion]
    exact ⟨fun ⟨h1, k, h2⟩ => ⟨k, h1, h2⟩, fun ⟨k, h1, h2⟩ => ⟨h1, k, h2⟩⟩
  rw [h]
  exact MeasurableSet.iUnion fun k => meas_graphAt e j k

/-! ### The theorem -/

/-- **Node 78.1, the seed part.** -/
theorem seedMeasurable (p : PairParameters) (P : Measure DirectedPair) (hP : OrderedResampling p P) (e : Exp)
    (j : Bool) : SeedMeasurable P e j := by
  have : IsProbabilityMeasure P := hP.1
  set S : Set DirectedPair := {x | ∃ l, lensProp e x j l} with hS
  have key : S =ᵐ[P] Prod.fst '' Graph e j := by
    filter_upwards [ae_good p P hP] with x hx
    obtain ⟨w, hw, -⟩ := wit_of_good hx
    apply propext
    constructor
    · intro h
      obtain ⟨d, hd⟩ := (exists_lens_iff hw e j).1 h
      exact ⟨(x, w, d), ⟨hw, hd⟩, rfl⟩
    · rintro ⟨⟨y, w', d⟩, ⟨hw', hd⟩, rfl⟩
      exact (exists_lens_iff hw' e j).2 ⟨d, hd⟩
  have h1 : NullMeasurableSet S P :=
    (InteractingSLE.analyticSet_nullMeasurableSet
      ((meas_graph e j).analyticSet_image measurable_fst) P).congr key.symm
  refine ⟨h1, ?_, Eventually.of_forall fun x h => ?_⟩
  · refine NullMeasurable.aemeasurable fun U hU => ?_
    have hu : Measurable fun q : DirectedPair × Wt × Dt => q.2.2.u.1 :=
      measurable_subtype_coe.comp measurable_snd.snd.snd.snd.snd
    have hB := ((meas_graph e j).inter (hu hU)).analyticSet_image (measurable_fst (α := DirectedPair) (β := Wt × Dt))
    have e2 : ((fun x => chartSeed e x j) ⁻¹' U ∩ S : Set DirectedPair) =ᵐ[P]
        Prod.fst '' (Graph e j ∩ (fun q : DirectedPair × Wt × Dt => q.2.2.u.1) ⁻¹' U) := by
      filter_upwards [ae_good p P hP] with x hx
      obtain ⟨w, hw, -⟩ := wit_of_good hx
      apply propext
      constructor
      · rintro ⟨hU', h⟩
        obtain ⟨d, hd⟩ := (exists_lens_iff hw e j).1 h
        refine ⟨(x, w, d), ⟨⟨hw, hd⟩, ?_⟩, rfl⟩
        show d.u.1 ∈ U
        obtain ⟨k, hd⟩ := hd
        rw [← chartSeed_eq hw hd]; exact hU'
      · rintro ⟨⟨y, w', d⟩, ⟨⟨hw', hd⟩, hmem⟩, rfl⟩
        refine ⟨?_, (exists_lens_iff hw' e j).2 ⟨d, hd⟩⟩
        show chartSeed e y j ∈ U
        obtain ⟨k, hd⟩ := hd
        rw [chartSeed_eq hw' hd]; exact hmem
    have h3 : NullMeasurableSet ((fun x => chartSeed e x j) ⁻¹' U ∩ S) P :=
      (InteractingSLE.analyticSet_nullMeasurableSet hB P).congr e2.symm
    obtain ⟨T, -, hTm, hTe⟩ := h3.exists_measurable_superset_ae_eq
    refine hTm.nullMeasurableSet.congr ?_
    refine (ae_restrict_iff'₀ h1).2 ?_
    filter_upwards [hTe] with x hx hxS
    have h4 : (x ∈ T) = (x ∈ (fun x => chartSeed e x j) ⁻¹' U ∩ S) := hx
    apply propext
    show x ∈ T ↔ x ∈ (fun x => chartSeed e x j) ⁻¹' U
    rw [h4]
    exact and_iff_left hxS
  · have hL : lensProp e x j (lensOf e x j) := Classical.epsilon_spec h
    obtain ⟨-, ⟨u, hu, -, hz⟩, -⟩ := hL
    exact (Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j) ⟨u, hu, hz⟩).1

end IGBlueprint.SeedM
end
