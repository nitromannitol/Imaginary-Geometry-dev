import IGBlueprint.Lib.N9_4RemoveOne
import IGBlueprint.Lib.N9_4Conjugate
import IGBlueprint.Lib.N8_2C3Free
import IGBlueprint.Lib.N8_2ULC
import IGBlueprint.Lib.N8_2Jordan
import IGBlueprint.Lib.N7_4ShieldUniq
import IGBlueprint.Lib.N74_1Scale
import IGBlueprint.Lib.N74_1Ray
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.ChartChoice
import IGBlueprint.Lib.PocketExist
import IGBlueprint.Lib.N9_3_OpenImage

/-!
# Node 9.4: the redraw integral is continuous in the pair of shields

The region between two safe shields is a Jordan domain. Its boundary loop depends uniformly on
the two curves, so the normalized Riemann maps converge uniformly (kernel convergence), and the
strip charts can be normalized to converge uniformly on the closed half-plane.
-/

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N9_4Redraw

open IGBlueprint IGBlueprint.Lib
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.Orientation (windNum)
open QuantumZipper.CA.Kernel (KernelConvergesTo)
open scoped ComplexOrder

noncomputable section

/-! ### A continuity principle -/

theorem continuousOn_leftInv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) {s : Set Y} {g : Y → X}
    (hgs : MapsTo g s K) (hfg : ∀ y ∈ s, f (g y) = y) (hgf : ∀ x ∈ K, g (f x) = x) :
    ContinuousOn g s := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨f '' (K ∩ t), ?_, ?_⟩
  · exact ((hK.inter_right ht).image_of_continuousOn (hf.mono inter_subset_left)).isClosed
  · ext y
    constructor
    · rintro ⟨hy, hys⟩
      exact ⟨⟨g y, ⟨hgs hys, hy⟩, hfg y hys⟩, hys⟩
    · rintro ⟨⟨x, hx, rfl⟩, hys⟩
      refine ⟨?_, hys⟩
      show g (f x) ∈ t
      rw [hgf x hx.1]; exact hx.2

/-! ### The Cayley map from the closed half-plane to the closed disk -/

def mC (p : Sph) : ℂ := p.elim 1 (fun z => (z - I) / (z + I))

theorem mC_pt (z : ℂ) : mC (pt z) = (z - I) / (z + I) := rfl

theorem mC_pole : mC pole = 1 := rfl

theorem closure_half_cases {p : Sph} (hp : p ∈ closure half) :
    p = pole ∨ ∃ z : ℂ, p = pt z ∧ 0 ≤ z.im := by
  have hcl : IsClosed (insert pole (pt '' {z : ℂ | 0 ≤ z.im}) : Set Sph) := by
    refine (OnePoint.isClosed_iff_of_mem (mem_insert _ _)).2 ?_
    have e : ((↑) : ℂ → Sph) ⁻¹' (insert pole (pt '' {z : ℂ | 0 ≤ z.im})) =
        {z : ℂ | 0 ≤ z.im} := by
      ext z
      constructor
      · rintro (h | ⟨w, hw, he⟩)
        · exact absurd h (OnePoint.coe_ne_infty z)
        · exact (OnePoint.coe_injective he) ▸ hw
      · exact fun h => Or.inr ⟨z, h, rfl⟩
    show IsClosed (((↑) : ℂ → Sph) ⁻¹' (insert pole (pt '' {z : ℂ | 0 ≤ z.im})))
    rw [e]
    exact isClosed_le continuous_const Complex.continuous_im
  have hsub : half ⊆ insert pole (pt '' {z : ℂ | 0 ≤ z.im}) := by
    rintro _ ⟨z, hz, rfl⟩
    exact Or.inr ⟨z, (show (0 : ℝ) ≤ z.im from le_of_lt hz), rfl⟩
  rcases closure_minimal hsub hcl hp with h | ⟨z, hz, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨z, rfl, hz⟩

theorem add_I_ne {z : ℂ} (h : 0 ≤ z.im) : z + I ≠ 0 := by
  intro e
  have := congrArg Complex.im e
  simp at this
  linarith

theorem cayley_mC {p : Sph} (hp : p ∈ closure half) : N7_4.cayley (mC p) = p := by
  rcases closure_half_cases hp with rfl | ⟨z, rfl, hz⟩
  · rw [mC_pole]; simp [N7_4.cayley]
  · have h0 := add_I_ne hz
    have hne : (z - I) / (z + I) ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq h0] at h
      have := congrArg Complex.im h
      simp at this
      linarith
    rw [mC_pt, N7_4.cayley, if_neg hne]
    congr 1
    have h1 : 1 + (z - I) / (z + I) = 2 * z / (z + I) := by field_simp; ring
    have h2 : 1 - (z - I) / (z + I) = 2 * I / (z + I) := by field_simp; ring
    rw [N7_4.cayleyℂ, h1, h2]
    field_simp

theorem mC_cayley {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) : mC (N7_4.cayley w) = w := by
  by_cases h1 : w = 1
  · subst h1; simp [N7_4.cayley, mC_pole]
  · have hw1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    rw [N7_4.cayley, if_neg h1, mC_pt]
    have h2 : N7_4.cayleyℂ w - I = 2 * I * w / (1 - w) := by
      rw [N7_4.cayleyℂ]; field_simp; ring
    have h3 : N7_4.cayleyℂ w + I = 2 * I / (1 - w) := by
      rw [N7_4.cayleyℂ]; field_simp; ring
    rw [h2, h3]
    field_simp

theorem norm_mC_le {p : Sph} (hp : p ∈ closure half) : ‖mC p‖ ≤ 1 := by
  rcases closure_half_cases hp with rfl | ⟨z, rfl, hz⟩
  · simp [mC_pole]
  · rw [mC_pt, norm_div, div_le_one (norm_pos_iff.2 (add_I_ne hz))]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    nlinarith

theorem norm_mC_lt {p : Sph} (hp : p ∈ half) : ‖mC p‖ < 1 := by
  obtain ⟨z, hz, rfl⟩ := hp
  have hz' : 0 < z.im := hz
  rw [mC_pt, norm_div, div_lt_one (norm_pos_iff.2 (add_I_ne hz'.le))]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply]
  nlinarith

theorem continuousOn_mC : ContinuousOn mC (closure half) :=
  continuousOn_leftInv (isCompact_closedBall (0 : ℂ) 1) N7_4.continuousOn_cayley
    (fun _ hp => mem_closedBall_zero_iff.2 (norm_mC_le hp)) (fun _ hp => cayley_mC hp)
    (fun _ hw => mC_cayley hw)

theorem mC_injOn : InjOn mC (closure half) := fun p hp q hq h => by
  rw [← cayley_mC hp, h, cayley_mC hq]

theorem mC_zero : mC (pt 0) = -1 := by
  rw [mC_pt, zero_sub, zero_add, neg_div, div_self I_ne_zero]

theorem pole_mem_closure_half : pole ∈ closure half := N17_2Chart.pole_mem

theorem pt_zero_mem_closure_half : pt 0 ∈ closure half := by
  have := N9_8.realPt_mem_closure_half 0
  simpa [realPt] using this

/-! ### The boundary loop of a pair of walls -/

structure Walls (f g : RawCurve) : Prop where
  f0 : f 0 = pt 0
  f1 : f 1 = pole
  g0 : g 0 = pt 0
  g1 : g 1 = pole
  fi : Function.Injective f
  gi : Function.Injective g
  fc : ∀ u, f u ∈ closure half
  gc : ∀ u, g u ∈ closure half
  dis : ∀ s t : unitInterval, s ≠ 0 → s ≠ 1 → t ≠ 0 → t ≠ 1 → f s ≠ g t

def cl (x : ℝ) : unitInterval := projIcc 0 1 zero_le_one x

theorem cl_of {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : cl x = ⟨x, hx⟩ :=
  projIcc_of_mem zero_le_one hx

theorem cl_zero : cl 0 = 0 := cl_of ⟨le_rfl, zero_le_one⟩

theorem cl_one : cl 1 = 1 := cl_of ⟨zero_le_one, le_rfl⟩

theorem continuous_cl : Continuous cl := continuous_projIcc (h := zero_le_one)

def hl (f g : RawCurve) (α : ℝ) : ℂ :=
  if α ≤ π then mC (f (cl (1 - α / π))) else mC (g (cl (α / π - 1)))

def loop (f g : RawCurve) (z : ℂ) : ℂ := hl f g (arg (-z) + π)

def expo (α : ℝ) : ℂ := Complex.exp ((α : ℂ) * I)

theorem continuous_expo : Continuous expo := by unfold expo; fun_prop

theorem norm_expo (α : ℝ) : ‖expo α‖ = 1 := Complex.norm_exp_ofReal_mul_I α

theorem expo_arg {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    arg (-z) + π ∈ Ioc 0 (2 * π) ∧ expo (arg (-z) + π) = z := by
  have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  refine ⟨⟨by linarith [neg_pi_lt_arg (-z)], by linarith [arg_le_pi (-z)]⟩, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg, hn, ofReal_one, one_mul] at h
  unfold expo
  rw [ofReal_add, add_mul, Complex.exp_add, h, Complex.exp_pi_mul_I]
  ring

theorem hl_zero {f g : RawCurve} (W : Walls f g) : hl f g 0 = 1 := by
  rw [hl, if_pos Real.pi_pos.le, zero_div, sub_zero, cl_one, W.f1, mC_pole]

theorem hl_two_pi {f g : RawCurve} (W : Walls f g) : hl f g (2 * π) = 1 := by
  have h : ¬ 2 * π ≤ π := by linarith [Real.pi_pos]
  rw [hl, if_neg h, mul_div_cancel_right₀ _ Real.pi_ne_zero,
    show (2 : ℝ) - 1 = 1 by norm_num, cl_one, W.g1, mC_pole]

theorem continuous_hl {f g : RawCurve} (W : Walls f g) : Continuous (hl f g) := by
  have hf : Continuous fun α : ℝ => mC (f (cl (1 - α / π))) :=
    continuousOn_mC.comp_continuous (f.continuous.comp (continuous_cl.comp (by fun_prop)))
      fun _ => W.fc _
  have hg : Continuous fun α : ℝ => mC (g (cl (α / π - 1))) :=
    continuousOn_mC.comp_continuous (g.continuous.comp (continuous_cl.comp (by fun_prop)))
      fun _ => W.gc _
  refine Continuous.if_le hf hg continuous_id continuous_const fun α hα => ?_
  have hα' : α = π := hα
  rw [hα', div_self Real.pi_ne_zero, sub_self, cl_zero, W.f0, W.g0]

theorem loop_expo {f g : RawCurve} (W : Walls f g) {α : ℝ} (hα : α ∈ Icc 0 (2 * π)) :
    loop f g (expo α) = hl f g α := by
  unfold loop
  rcases hα.1.lt_or_eq with h0 | h0
  · have he : -expo α = expo (α - π) := by
      unfold expo
      rw [ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
      ring
    have ha : arg (expo (α - π)) = α - π := by
      unfold expo
      rw [Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [hα.2]⟩
    rw [he, ha, sub_add_cancel]
  · subst h0
    have he : -expo 0 = -1 := by simp [expo]
    rw [he, Complex.arg_neg_one, ← two_mul, hl_two_pi W, hl_zero W]

theorem continuousOn_loop {f g : RawCurve} (W : Walls f g) :
    ContinuousOn (loop f g) (sphere 0 1) := by
  refine continuousOn_iff_isClosed.2 fun t ht =>
    ⟨expo '' (Icc 0 (2 * π) ∩ hl f g ⁻¹' t), ?_, ?_⟩
  · exact ((isCompact_Icc.inter_right (ht.preimage (continuous_hl W))).image
      continuous_expo).isClosed
  · ext z
    constructor
    · rintro ⟨hz, hzs⟩
      obtain ⟨h1, h2⟩ := expo_arg hzs
      exact ⟨⟨_, ⟨Ioc_subset_Icc_self h1, hz⟩, h2⟩, hzs⟩
    · rintro ⟨⟨α, hα, rfl⟩, hzs⟩
      refine ⟨?_, hzs⟩
      show loop f g (expo α) ∈ t
      rw [loop_expo W hα.1]; exact hα.2

theorem hl_injOn {f g : RawCurve} (W : Walls f g) : InjOn (hl f g) (Ioc 0 (2 * π)) := by
  have hπ := Real.pi_pos
  have hA : ∀ α ∈ Ioc (0 : ℝ) π, (1 - α / π) ∈ Ico (0 : ℝ) 1 := by
    intro α hα
    have h1 : α / π ≤ 1 := (div_le_one hπ).2 hα.2
    have h2 : 0 < α / π := div_pos hα.1 hπ
    exact ⟨by linarith, by linarith⟩
  have hB : ∀ α ∈ Ioc π (2 * π), (α / π - 1) ∈ Ioc (0 : ℝ) 1 := by
    intro α hα
    have h1 : 1 < α / π := (one_lt_div hπ).2 hα.1
    have h2 : α / π ≤ 2 := (div_le_iff₀ hπ).2 hα.2
    exact ⟨by linarith, by linarith⟩
  have mixed : ∀ α ∈ Ioc (0 : ℝ) π, ∀ β ∈ Ioc π (2 * π), hl f g α ≠ hl f g β := by
    intro α hα β hβ h
    rw [hl, if_pos hα.2, hl, if_neg (not_le.2 hβ.1)] at h
    have he := mC_injOn (W.fc _) (W.gc _) h
    have hs := hA α hα
    have ht := hB β hβ
    have hsI : (1 - α / π) ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have htI : (β / π - 1) ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    rw [cl_of hsI, cl_of htI] at he
    set s : unitInterval := ⟨_, hsI⟩ with hsdef
    set t : unitInterval := ⟨_, htI⟩ with htdef
    have ht0 : t ≠ 0 := fun e => ht.1.ne' (congrArg Subtype.val e)
    have hs1 : s ≠ 1 := fun e => hs.2.ne (congrArg Subtype.val e)
    by_cases hs0 : s = 0
    · rw [hs0, W.f0, ← W.g0] at he
      exact ht0 (W.gi he).symm
    by_cases ht1 : t = 1
    · rw [ht1, W.g1, ← W.f1] at he
      exact hs1 (W.fi he)
    exact W.dis s t hs0 hs1 ht0 ht1 he
  intro α hα β hβ h
  rcases le_or_gt α π with ha | ha <;> rcases le_or_gt β π with hb | hb
  · rw [hl, if_pos ha, hl, if_pos hb] at h
    have he := W.fi (mC_injOn (W.fc _) (W.fc _) h)
    rw [cl_of (Ico_subset_Icc_self (hA α ⟨hα.1, ha⟩)),
      cl_of (Ico_subset_Icc_self (hA β ⟨hβ.1, hb⟩))] at he
    have h' : 1 - α / π = 1 - β / π := congrArg Subtype.val he
    have : α / π = β / π := by linarith
    exact (div_left_inj' Real.pi_ne_zero).1 this
  · exact absurd h (mixed α ⟨hα.1, ha⟩ β ⟨hb, hβ.2⟩)
  · exact absurd h.symm (mixed β ⟨hβ.1, hb⟩ α ⟨ha, hα.2⟩)
  · rw [hl, if_neg (not_le.2 ha), hl, if_neg (not_le.2 hb)] at h
    have he := W.gi (mC_injOn (W.gc _) (W.gc _) h)
    rw [cl_of (Ioc_subset_Icc_self (hB α ⟨ha, hα.2⟩)),
      cl_of (Ioc_subset_Icc_self (hB β ⟨hb, hβ.2⟩))] at he
    have h' : α / π - 1 = β / π - 1 := congrArg Subtype.val he
    have : α / π = β / π := by linarith
    exact (div_left_inj' Real.pi_ne_zero).1 this

theorem injOn_loop {f g : RawCurve} (W : Walls f g) : InjOn (loop f g) (sphere 0 1) := by
  intro z hz w hw h
  obtain ⟨h1, h2⟩ := expo_arg hz
  obtain ⟨h3, h4⟩ := expo_arg hw
  have := hl_injOn W h1 h3 h
  rw [← h2, ← h4, this]

theorem image_loop {f g : RawCurve} (W : Walls f g) :
    loop f g '' sphere 0 1 = mC '' (range f ∪ range g) := by
  have hπ := Real.pi_pos
  apply Subset.antisymm
  · rintro _ ⟨z, -, rfl⟩
    unfold loop hl
    split_ifs
    · exact ⟨_, Or.inl ⟨_, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨_, rfl⟩, rfl⟩
  · have key : ∀ α ∈ Icc (0 : ℝ) (2 * π), hl f g α ∈ loop f g '' sphere 0 1 := fun α hα =>
      ⟨expo α, mem_sphere_zero_iff_norm.2 (norm_expo α), loop_expo W hα⟩
    rintro _ ⟨p, (⟨u, rfl⟩ | ⟨u, rfl⟩), rfl⟩
    · have hα : π * (1 - u.1) ∈ Icc (0 : ℝ) (2 * π) :=
        ⟨mul_nonneg hπ.le (by linarith [u.2.2]), by nlinarith [u.2.1]⟩
      have hle : π * (1 - u.1) ≤ π := by nlinarith [u.2.1]
      have e : hl f g (π * (1 - u.1)) = mC (f u) := by
        rw [hl, if_pos hle, mul_div_cancel_left₀ _ Real.pi_ne_zero, sub_sub_cancel, cl_of u.2]
      exact e ▸ key _ hα
    · rcases u.2.1.lt_or_eq with hu | hu
      · have hα : π * (1 + u.1) ∈ Icc (0 : ℝ) (2 * π) :=
          ⟨mul_nonneg hπ.le (by linarith [u.2.1]), by nlinarith [u.2.2]⟩
        have hlt : ¬ π * (1 + u.1) ≤ π := by
          have := mul_pos hπ hu
          linarith
        have e : hl f g (π * (1 + u.1)) = mC (g u) := by
          rw [hl, if_neg hlt, mul_div_cancel_left₀ _ Real.pi_ne_zero, add_sub_cancel_left,
            cl_of u.2]
        exact e ▸ key _ hα
      · have hu0 : u = 0 := Subtype.ext hu.symm
        have e : hl f g π = mC (g u) := by
          rw [hl, if_pos le_rfl, div_self Real.pi_ne_zero, sub_self, cl_zero, W.f0, hu0, W.g0]
        exact e ▸ key _ ⟨hπ.le, by linarith⟩

/-! ### The region between two walls in the disk -/

theorem isOpen_half' : IsOpen half := by
  have h : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  exact OnePoint.isOpen_image_coe.2 h

theorem chart_facts {L R : Curve} {U : Region} {g : SphereMap} (h : IsBetween L R U g)
    (hU : U ⊆ half) {f f' : RawCurve} (hf : range f = L.trace) (hf' : range f' = R.trace)
    (hf0 : L.start = pt 0) (hf1 : L.finish = pole) :
    IsOpen (mC '' U) ∧ IsConnected (mC '' U) ∧ mC '' U ⊆ ball 0 1 ∧
      frontier (mC '' U) = mC '' (range f ∪ range f') := by
  obtain ⟨hstrip, hR0, hR1, hbl, hbr⟩ := h
  obtain ⟨⟨⟨⟨-, hUr, hbij, -, -⟩, hcont⟩, h0, h1⟩, hinj⟩ := hstrip
  have hUcl : U ⊆ closure half := hU.trans subset_closure
  have hopen : IsOpen (mC '' U) := by
    have e : mC '' U = ball 0 1 ∩ N7_4.cayley ⁻¹' U := by
      apply Subset.antisymm
      · rintro _ ⟨p, hp, rfl⟩
        refine ⟨mem_ball_zero_iff.2 (norm_mC_lt (hU hp)), ?_⟩
        show N7_4.cayley (mC p) ∈ U
        rw [cayley_mC (hUcl hp)]; exact hp
      · rintro w ⟨hw, hwU⟩
        exact ⟨_, hwU, mC_cayley (ball_subset_closedBall hw)⟩
    rw [e]
    exact (N7_4.continuousOn_cayley.mono ball_subset_closedBall).isOpen_inter_preimage
      isOpen_ball hUr.1
  have hconn : IsConnected (mC '' U) := hUr.2.image _ (continuousOn_mC.mono hUcl)
  have hsub : mC '' U ⊆ ball 0 1 := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_ball_zero_iff.2 (norm_mC_lt (hU hp))
  refine ⟨hopen, hconn, hsub, ?_⟩
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hgU : g '' half = U := hbij.image_eq
  have hgcl : g '' closure half ⊆ closure half := by
    refine (hcont.image_closure).trans ?_
    rw [hgU]
    exact closure_minimal hUcl isClosed_closure
  set m : Sph → ℂ := mC ∘ g with hm
  have hmc : ContinuousOn m (closure half) :=
    continuousOn_mC.comp hcont fun p hp => hgcl ⟨p, hp, rfl⟩
  have hmi : InjOn m (closure half) := mC_injOn.comp hinj fun p hp => hgcl ⟨p, hp, rfl⟩
  have hG : mC '' U = m '' half := by rw [hm, image_comp, hgU]
  have hclG : closure (mC '' U) = m '' closure half := by
    rw [hG]
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn hmc).isClosed
    · exact hmc.image_closure
  have hfr : frontier (mC '' U) = m '' (closure half \ half) := by
    rw [hopen.frontier_eq, hclG, hG]
    apply Subset.antisymm
    · rintro _ ⟨⟨p, hp, rfl⟩, hn⟩
      exact ⟨p, ⟨hp, fun h => hn ⟨p, h, rfl⟩⟩, rfl⟩
    · rintro _ ⟨p, ⟨hp, hn⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      rintro ⟨q, hq, he⟩
      exact hn (hmi (subset_closure hq) hp he ▸ hq)
  have hbd : closure half \ half =
      ({pt 0, pole} : Set Sph) ∪ Side.left.physicalRay ∪ Side.right.physicalRay := by
    apply Subset.antisymm
    · rintro p ⟨hp, hn⟩
      rcases closure_half_cases hp with rfl | ⟨z, rfl, hz⟩
      · exact Or.inl (Or.inl (Or.inr rfl))
      · have hz0 : z.im = 0 := by
          rcases hz.lt_or_eq with h | h
          · exact absurd ⟨z, h, rfl⟩ hn
          · exact h.symm
        have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz0])
        rcases lt_trichotomy z.re 0 with h | h | h
        · refine Or.inl (Or.inr ⟨z.re, ?_, ?_⟩)
          · show 0 < -1 * z.re
            linarith
          · show pt (z.re : ℂ) = pt z
            rw [← hzr]
        · refine Or.inl (Or.inl (Or.inl ?_))
          rw [hzr, h, ofReal_zero]
        · refine Or.inr ⟨z.re, ?_, ?_⟩
          · show 0 < 1 * z.re
            linarith
          · show pt (z.re : ℂ) = pt z
            rw [← hzr]
    · have hreal : ∀ t : ℝ, realPt t ∈ closure half \ half := by
        intro t
        refine ⟨N9_8.realPt_mem_closure_half t, ?_⟩
        rintro ⟨z, hz, he⟩
        have e : z = (t : ℂ) := OnePoint.coe_injective he
        have : 0 < z.im := hz
        rw [e, ofReal_im] at this
        exact lt_irrefl 0 this
      rintro p ((h | h) | h)
      · rcases h with rfl | h
        · have := hreal 0
          simpa [realPt] using this
        · rw [mem_singleton_iff] at h
          subst h
          refine ⟨pole_mem_closure_half, ?_⟩
          rintro ⟨z, -, he⟩
          exact OnePoint.coe_ne_infty z he
      · obtain ⟨t, -, rfl⟩ := h
        exact hreal t
      · obtain ⟨t, -, rfl⟩ := h
        exact hreal t
  have htr : ∀ c : Curve, c.trace = {c.start, c.finish} ∪ c.openTrace := by
    intro c
    have e : unitInterval = ({0, 1} : Set ℝ) ∪ Ioo 0 1 := by
      ext t
      constructor
      · intro ht
        rcases ht.1.lt_or_eq with h | h
        · rcases ht.2.lt_or_eq with h' | h'
          · exact Or.inr ⟨h, h'⟩
          · exact Or.inl (Or.inr h')
        · exact Or.inl (Or.inl h.symm)
      · rintro ((rfl | h) | h)
        · exact ⟨le_rfl, zero_le_one⟩
        · rw [mem_singleton_iff] at h
          subst h
          exact ⟨zero_le_one, le_rfl⟩
        · exact Ioo_subset_Icc_self h
    show c.run '' unitInterval = {c.run 0, c.run 1} ∪ c.run '' Ioo 0 1
    rw [e, image_union, image_pair]
  have himg : g '' (closure half \ half) = L.trace ∪ R.trace := by
    rw [hbd, image_union, image_union, image_pair, h0, h1]
    have el : g '' Side.left.physicalRay = L.openTrace := hbl
    have er : g '' Side.right.physicalRay = R.openTrace := hbr
    rw [el, er, htr L, htr R, hR0, hR1]
    ext p
    simp only [mem_union]
    tauto
  rw [hfr, hm, image_comp, himg, hf, hf']

/-! ### Stability of the interior under uniform change of the boundary loop -/

theorem eventually_ball_subset {G : Set ℂ} {Gn : ℕ → Set ℂ} {Φ : ℂ → ℂ}
    (hΦc : ContinuousOn Φ (closedBall 0 1)) (hΦi : InjOn Φ (closedBall 0 1))
    (hΦd : DifferentiableOn ℂ Φ (ball 0 1)) (hΦim : Φ '' ball 0 1 = G) (hGo : IsOpen G)
    (hΦfr : Φ '' sphere 0 1 = frontier G)
    (hGno : ∀ n, IsOpen (Gn n)) (hGnc : ∀ n, IsConnected (Gn n))
    (hGnb : ∀ n, Gn n ⊆ ball 0 1) {γ : ℕ → ℂ → ℂ} (hγc : ∀ n, ContinuousOn (γ n) (sphere 0 1))
    (hγi : ∀ n, InjOn (γ n) (sphere 0 1)) (hγfr : ∀ n, γ n '' sphere 0 1 = frontier (Gn n))
    (hu : TendstoUniformlyOn γ Φ atTop (sphere 0 1)) {w : ℂ} (hw : w ∈ G) :
    ∃ d > 0, ball w d ⊆ G ∧ ∀ᶠ n in atTop, ball w d ⊆ Gn n := by
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hGo w hw
  refine ⟨d / 2, half_pos hd, (ball_subset_ball (by linarith)).trans hball, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu (d / 2) (half_pos hd)] with n hn
  intro w' hw'
  have hw'G : w' ∈ G := hball (ball_subset_ball (by linarith) hw')
  set c : ℝ → ℂ := fun t => circleMap 0 1 (2 * π * t) with hc
  have hcS : ∀ t, c t ∈ sphere (0 : ℂ) 1 := fun t => circleMap_mem_sphere _ zero_le_one _
  have hcc : Continuous c := (continuous_circleMap 0 1).comp (by fun_prop)
  have hcl : c 0 = c 1 := by
    simp only [hc, mul_zero, mul_one]
    rw [← zero_add (2 * π), periodic_circleMap 0 1 0]
  have hδc : ContinuousOn (Φ ∘ c) (Icc 0 1) :=
    (hΦc.mono sphere_subset_closedBall).comp hcc.continuousOn fun t _ => hcS t
  have hgc : ContinuousOn (γ n ∘ c) (Icc 0 1) := (hγc n).comp hcc.continuousOn fun t _ => hcS t
  have hfar : ∀ z ∈ sphere (0 : ℂ) 1, d / 2 ≤ ‖Φ z - w'‖ := by
    intro z hz
    have hzfr : Φ z ∈ frontier G := hΦfr ▸ mem_image_of_mem Φ hz
    have hnot : Φ z ∉ ball w d := fun h => (hGo.frontier_eq ▸ hzfr).2 (hball h)
    rw [mem_ball, not_lt] at hnot
    have hw'd : dist w' w < d / 2 := hw'
    have := dist_triangle (Φ z) w' w
    rw [← dist_eq_norm]
    linarith
  have hwind : windNum (γ n ∘ c) w' = windNum (Φ ∘ c) w' := by
    refine InteractingSLE.Orientation.windNum_eq_of_norm_sub_lt' hgc hδc
      (congrArg (γ n) hcl) (congrArg Φ hcl) fun t _ => ?_
    have h1 := hn (c t) (hcS t)
    rw [dist_comm, dist_eq_norm] at h1
    exact h1.trans_le (hfar _ (hcS t))
  have h1 : windNum (Φ ∘ c) w' = 1 := by
    rw [← hΦim] at hw'G
    obtain ⟨a, ha, rfl⟩ := hw'G
    exact InteractingSLE.Orientation.windNum_comp_circleMap_one_eq_one hΦc hΦd hΦi ha
  have hw'n : w' ∉ frontier (Gn n) := by
    rw [← hγfr n]
    rintro ⟨z, hz, he⟩
    have h2 := hn z hz
    rw [he] at h2
    have h3 := hfar z hz
    rw [← dist_eq_norm] at h3
    linarith
  have hJ : IsJordanCurve (frontier (Gn n)) := ⟨γ n, hγc n, hγi n, hγfr n⟩
  obtain ⟨x₁, -, x₀, -, -, hunb, -, hsplit, -, -⟩ := InteractingSLE.jordan_curve_components hJ
  obtain ⟨p, hp⟩ := (hGnc n).nonempty
  have hcomp := InteractingSLE.connectedComponentIn_compl_frontier_eq (hGno n) (hGnc n) hp
  have hGn1 : Gn n = connectedComponentIn (frontier (Gn n))ᶜ x₁ := by
    have hpc : p ∈ (frontier (Gn n))ᶜ := fun h => ((hGno n).frontier_eq ▸ h).2 hp
    rw [hsplit] at hpc
    rcases hpc with h | h
    · rw [connectedComponentIn_eq h, hcomp]
    · exfalso
      rw [connectedComponentIn_eq h, hcomp] at hunb
      exact hunb (isBounded_ball.subset (hGnb n))
  have hmem : w' ∈ (frontier (Gn n))ᶜ := hw'n
  rw [hsplit] at hmem
  rcases hmem with h | h
  · rw [hGn1]; exact h
  · exfalso
    have h0 : windNum (γ n ∘ c) w' = 0 := by
      refine InteractingSLE.Orientation.windNum_eq_zero_of_isPreconnected hgc
        (congrArg (γ n) hcl) isPreconnected_connectedComponentIn hunb ?_ h
      refine Set.disjoint_left.2 fun z hz hzγ => ?_
      obtain ⟨t, -, rfl⟩ := hzγ
      exact connectedComponentIn_subset _ _ hz (hγfr n ▸ mem_image_of_mem (γ n) (hcS t))
    rw [hwind, h1] at h0
    exact one_ne_zero h0

/-! ### Convergence of the normalized Riemann maps -/

theorem tendstoUniformlyOn_closedBall {φ : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hφ : ∀ n, ContinuousOn (φ n) (closedBall 0 1)) (hg : ContinuousOn g (closedBall 0 1))
    (h : TendstoUniformlyOn φ g atTop (ball 0 1)) :
    TendstoUniformlyOn φ g atTop (closedBall 0 1) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h (ε / 2) (half_pos hε)] with n hn
  intro x hx
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hc : ContinuousOn (fun y => dist (g y) (φ n y)) (closure (ball (0 : ℂ) 1)) := by
    rw [hcl]; exact continuous_dist.comp_continuousOn (hg.prodMk (hφ n))
  have : dist (g x) (φ n x) ≤ ε / 2 :=
    le_on_closure (f := fun y => dist (g y) (φ n y)) (g := fun _ => ε / 2)
      (fun y hy => (hn y hy).le) hc continuousOn_const (hcl ▸ hx)
  linarith

/-- The normalized maps of the domains `Gn` converge to the normalized map of `G` when the
boundary loops converge uniformly on the circle. -/
theorem tendsto_riemann {G : Set ℂ} {Gn : ℕ → Set ℂ} {Φ : ℂ → ℂ}
    (hΦc : ContinuousOn Φ (closedBall 0 1)) (hΦi : InjOn Φ (closedBall 0 1))
    (hΦd : DifferentiableOn ℂ Φ (ball 0 1)) (hΦim : Φ '' ball 0 1 = G) (hGo : IsOpen G)
    (hGc : IsConnected G) (hGb : G ⊆ ball 0 1) (h0 : 0 < deriv Φ 0)
    (hΦfr : Φ '' sphere 0 1 = frontier G)
    (hGno : ∀ n, IsOpen (Gn n)) (hGnc : ∀ n, IsConnected (Gn n))
    (hGnb : ∀ n, Gn n ⊆ ball 0 1) {γ : ℕ → ℂ → ℂ} (hγc : ∀ n, ContinuousOn (γ n) (sphere 0 1))
    (hγi : ∀ n, InjOn (γ n) (sphere 0 1)) (hγfr : ∀ n, γ n '' sphere 0 1 = frontier (Gn n))
    (hu : TendstoUniformlyOn γ Φ atTop (sphere 0 1)) :
    ∃ (N : ℕ) (Ψ : ℕ → ℂ → ℂ),
      (∀ n, ContinuousOn (Ψ n) (closedBall 0 1) ∧ InjOn (Ψ n) (closedBall 0 1) ∧
        DifferentiableOn ℂ (Ψ n) (ball 0 1) ∧ Ψ n '' ball 0 1 = Gn (n + N) ∧
        Ψ n '' sphere 0 1 = frontier (Gn (n + N))) ∧
      TendstoUniformlyOn Ψ Φ atTop (closedBall 0 1) := by
  set w0 := Φ 0 with hw0
  have h0G : w0 ∈ G := hΦim ▸ mem_image_of_mem Φ (mem_ball_self one_pos)
  have hstab := fun w (hw : w ∈ G) => eventually_ball_subset hΦc hΦi hΦd hΦim hGo hΦfr hGno
    hGnc hGnb hγc hγi hγfr hu hw
  obtain ⟨d, hd, hdG, hev⟩ := hstab w0 h0G
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  set τ : ℂ → ℂ := fun z => z - w0 with hτ
  set D := τ '' G with hD
  set G' : ℕ → Set ℂ := fun n => τ '' Gn (n + N) with hG'
  have hτh : ∀ s : Set ℂ, τ '' s = Homeomorph.subRight w0 '' s := fun s => rfl
  have hopen : ∀ s : Set ℂ, IsOpen s → IsOpen (τ '' s) := fun s hs =>
    hτh s ▸ (Homeomorph.subRight w0).isOpenMap s hs
  have hfr : ∀ s : Set ℂ, frontier (τ '' s) = τ '' frontier s := fun s =>
    ((Homeomorph.subRight w0).image_frontier s).symm
  have hτc : Continuous τ := by rw [hτ]; fun_prop
  have hτi : Function.Injective τ := sub_left_injective
  have hw01 : ‖w0‖ < 1 := mem_ball_zero_iff.1 (hGb h0G)
  have hτb : ∀ s : Set ℂ, s ⊆ ball 0 1 → τ '' s ⊆ ball 0 2 := by
    rintro s hs _ ⟨z, hz, rfl⟩
    have h1 := mem_ball_zero_iff.1 (hs hz)
    refine mem_ball_zero_iff.2 ?_
    have := norm_sub_le z w0
    show ‖z - w0‖ < 2
    linarith
  have hr : ∀ n, ball 0 (min d 1) ⊆ G' n := by
    intro n z hz
    have hz' : z + w0 ∈ ball w0 d := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact (mem_ball_zero_iff.1 hz).trans_le (min_le_left _ _)
    exact ⟨z + w0, hN (n + N) (Nat.le_add_left _ _) hz', add_sub_cancel_right z w0⟩
  have hrpos : 0 < min d 1 := lt_min hd one_pos
  have hex : ∀ n, ∃ φ : ℂ → ℂ, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
      DifferentiableOn ℂ φ (ball 0 1) ∧ φ 0 = 0 ∧ 0 < deriv φ 0 ∧ φ '' ball 0 1 = G' n ∧
      φ '' sphere 0 1 = frontier (G' n) := by
    intro n
    refine N8_2Jordan.exists_normalized_jordan (hopen _ (hGno _))
      ((hGnc _).isPreconnected.image _ hτc.continuousOn) (hr n (mem_ball_self hrpos))
      (isBounded_ball.subset (hτb _ (hGnb _))) ?_
    refine ⟨fun z => τ (γ (n + N) z), hτc.comp_continuousOn (hγc _), ?_, ?_⟩
    · exact fun a ha b hb h => hγi _ ha hb (hτi h)
    · rw [hfr, ← hγfr, image_image]
  choose φ hφc hφi hφd hφ0 hφ' hφim hφfr using hex
  set g : ℂ → ℂ := fun z => τ (Φ z) with hg
  have hgc : ContinuousOn g (closedBall 0 1) := hτc.comp_continuousOn hΦc
  have hgi : InjOn g (closedBall 0 1) := fun a ha b hb h => hΦi ha hb (hτi h)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := hΦd.sub_const w0
  have hgim : g '' ball 0 1 = D := by rw [hD, ← hΦim, image_image]
  have hg0 : g 0 = 0 := sub_self w0
  have hg' : 0 < deriv g 0 := by
    have e : deriv g 0 = deriv Φ 0 := by
      show deriv (fun z => Φ z - w0) 0 = deriv Φ 0
      exact deriv_sub_const w0
    rw [e]; exact h0
  set γ' : ℕ → ℂ → ℂ := fun n z => τ (γ (n + N) z) with hγ'
  have hγ'im : ∀ n, γ' n '' sphere 0 1 = frontier (G' n) := fun n => by
    rw [hG', hfr, ← hγfr, image_image]
  have hu' : TendstoUniformlyOn γ' g atTop (sphere 0 1) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [(tendsto_add_atTop_nat N).eventually
      (Metric.tendstoUniformlyOn_iff.1 hu ε hε)] with n hn
    intro z hz
    show dist (Φ z - w0) (γ (n + N) z - w0) < ε
    rw [dist_sub_right]
    exact hn z hz
  have hU : N8_2.UnifLocConn fun n => (G' n)ᶜ :=
    N8_2ULC.unifLocConn_of_boundary (G := G') (γ := γ') (g := g) (fun n => hopen _ (hGno _))
      (fun n => (hγ'im n).symm.subset)
      (fun n => by
        rw [hγ'im]
        exact fun z hz hzG => ((hopen _ (hGno _)).frontier_eq ▸ hz).2 hzG)
      (fun n => hτc.comp_continuousOn (hγc _))
      (fun n a ha b hb h => hγi _ ha hb (hτi h))
      (hgc.mono sphere_subset_closedBall) (hgi.mono sphere_subset_closedBall) hu'
  have hker : KernelConvergesTo G' D 0 := by
    refine ⟨Or.inr ⟨hopen _ hGo, hGc.image _ hτc.continuousOn, ?_, ⟨w0, h0G, sub_self w0⟩, ?_⟩, ?_⟩
    · intro h
      have h2 : (3 : ℂ) ∈ D := h ▸ mem_univ _
      have := mem_ball_zero_iff.1 (hτb G hGb h2)
      norm_num at this
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨e, he, -, heve⟩ := hstab w hw
      refine ⟨ball (τ w) e, ball_mem_nhds _ he, ?_⟩
      filter_upwards [(tendsto_add_atTop_nat N).eventually heve] with n hn
      intro z hz
      have hz' : z + w0 ∈ ball w e := by
        have e1 : dist (z + w0) w = dist z (τ w) := by
          rw [dist_eq_norm, dist_eq_norm]
          congr 1
          show z + w0 - w = z - (w - w0)
          ring
        rw [mem_ball, e1]; exact hz
      exact ⟨z + w0, hn hz', add_sub_cancel_right z w0⟩
    · intro w hw
      rw [hD, hfr, ← hΦfr, image_image] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact ⟨fun n => γ' n z, fun n => (hγ'im n).subset (mem_image_of_mem _ hz), hu'.tendsto_at hz⟩
  have hconv : TendstoUniformlyOn φ g atTop (ball 0 1) :=
    N8_2C3Free.kernel_uniform_proved (G := G') (D := D) (R := 2) hrpos
      ((min_le_right _ _).trans_lt one_lt_two)
      (fun n => ⟨hopen _ (hGno _), (hGnc _).image _ hτc.continuousOn⟩)
      (fun n => ⟨hr n, hτb _ (hGnb _)⟩) hU hφd (fun n => (hφi n).mono ball_subset_closedBall) hφim hφ0 hφ' hgd (hgi.mono ball_subset_closedBall) hgim hg0 hg' hker
  have hconv' := tendstoUniformlyOn_closedBall hφc hgc hconv
  have hback : ∀ s : Set ℂ, (fun z => z + w0) '' (τ '' s) = s := fun s => by
    rw [image_image]
    simp [hτ]
  refine ⟨N, fun n z => φ n z + w0, fun n => ⟨(hφc n).add continuousOn_const, ?_,
    (hφd n).add_const w0, ?_, ?_⟩, ?_⟩
  · exact fun a ha b hb h => hφi n ha hb (add_right_cancel h)
  · rw [← hback (Gn (n + N))]
    show (fun z => φ n z + w0) '' ball 0 1 = (fun z => z + w0) '' G' n
    rw [← hφim n, image_image]
  · have h1 : (fun z => φ n z + w0) '' sphere 0 1 = (fun z => z + w0) '' frontier (G' n) := by
      rw [← hφfr n, image_image]
    rw [h1, hG', hfr, hback]
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv' ε hε] with n hn
    intro z hz
    have e : Φ z = g z + w0 := (sub_add_cancel _ _).symm
    rw [e, dist_add_right]
    exact hn z hz

/-! ### The Möbius map from the half-plane with given images of `0` and `∞` -/

def om (a b : ℂ) : ℂ := expo ((arg (-(a / b)) + π) / 2)

def Tm (a b : ℂ) (p : Sph) : ℂ :=
  p.elim b (fun z => b * ((z - om a b) / (z - conj (om a b))))

theorem Tm_pt (a b z : ℂ) : Tm a b (pt z) = b * ((z - om a b) / (z - conj (om a b))) := rfl

theorem Tm_pole (a b : ℂ) : Tm a b pole = b := rfl

theorem om_facts {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    0 < (om a b).im ∧ ‖om a b‖ = 1 ∧ om a b * om a b = a / b := by
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
  have hu : ‖-(a / b)‖ = 1 := by rw [norm_neg, norm_div, ha, hb, div_one]
  have hne : arg (-(a / b)) ≠ π := by
    intro h
    have h1 := Complex.norm_mul_exp_arg_mul_I (-(a / b))
    rw [hu, h, ofReal_one, one_mul, Complex.exp_pi_mul_I] at h1
    have h2 : a / b = 1 := by linear_combination h1
    exact hab ((div_eq_one_iff_eq hb0).1 h2)
  have h1 := neg_pi_lt_arg (-(a / b))
  have h2 := lt_of_le_of_ne (arg_le_pi (-(a / b))) hne
  refine ⟨?_, norm_expo _, ?_⟩
  · unfold om expo
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  · unfold om expo
    rw [← Complex.exp_add]
    have e : (((arg (-(a / b)) + π) / 2 : ℝ) : ℂ) * I + (((arg (-(a / b)) + π) / 2 : ℝ) : ℂ) * I
        = (arg (-(a / b)) : ℂ) * I + π * I := by
      push_cast; ring
    have h3 := Complex.norm_mul_exp_arg_mul_I (-(a / b))
    rw [hu, ofReal_one, one_mul] at h3
    rw [e, Complex.exp_add, h3, Complex.exp_pi_mul_I]
    ring

theorem sub_conj_ne {ω z : ℂ} (hω : 0 < ω.im) (hz : 0 ≤ z.im) : ω.im ≤ ‖z - conj ω‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [sub_im, conj_im, sub_neg_eq_add, abs_of_pos (by linarith)]
  linarith

theorem norm_sub_le_conj {ω z : ℂ} (hω : 0 ≤ ω.im) (hz : 0 ≤ z.im) :
    ‖z - ω‖ ≤ ‖z - conj ω‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply]
  nlinarith [mul_nonneg hω hz]

theorem Tm_zero {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    Tm a b (pt 0) = a := by
  obtain ⟨-, hn, hsq⟩ := om_facts ha hb hab
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
  have hω0 : om a b ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
  have hc : conj (om a b) = (om a b)⁻¹ := (Complex.inv_eq_conj hn).symm
  rw [Tm_pt, zero_sub, zero_sub, neg_div_neg_eq, hc, div_inv_eq_mul, hsq,
    mul_div_cancel₀ _ hb0]

theorem Tm_mem_ball {a b z : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) (hz : 0 < z.im) :
    Tm a b (pt z) ∈ ball (0 : ℂ) 1 := by
  obtain ⟨hω, -, -⟩ := om_facts ha hb hab
  have hden := hω.trans_le (sub_conj_ne hω hz.le)
  rw [mem_ball_zero_iff, Tm_pt, norm_mul, hb, one_mul, norm_div, div_lt_one hden,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply]
  nlinarith [mul_pos hω hz]

theorem Tm_maps {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    MapsTo (Tm a b) (closure half) (closedBall 0 1) := by
  obtain ⟨hω, -, -⟩ := om_facts ha hb hab
  intro p hp
  rcases closure_half_cases hp with rfl | ⟨z, rfl, hz⟩
  · rw [Tm_pole, mem_closedBall_zero_iff, hb]
  · have hden := hω.trans_le (sub_conj_ne hω hz)
    rw [mem_closedBall_zero_iff, Tm_pt, norm_mul, hb, one_mul, norm_div, div_le_one hden]
    exact norm_sub_le_conj hω.le hz

theorem Tm_injOn {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    InjOn (Tm a b) (closure half) := by
  obtain ⟨hω, -, -⟩ := om_facts ha hb hab
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
  have hωω : om a b ≠ conj (om a b) := by
    intro h
    have := congrArg Complex.im h
    rw [conj_im] at this
    linarith
  have hden : ∀ z : ℂ, 0 ≤ z.im → z - conj (om a b) ≠ 0 := fun z hz =>
    norm_pos_iff.1 (hω.trans_le (sub_conj_ne hω hz))
  have hpole : ∀ z : ℂ, 0 ≤ z.im → Tm a b (pt z) ≠ b := by
    intro z hz h
    rw [Tm_pt] at h
    have h1 : (z - om a b) / (z - conj (om a b)) = 1 :=
      mul_left_cancel₀ hb0 (by rw [h, mul_one])
    rw [div_eq_one_iff_eq (hden z hz)] at h1
    exact hωω (sub_right_injective h1)
  intro p hp q hq h
  rcases closure_half_cases hp with rfl | ⟨z, rfl, hz⟩ <;>
    rcases closure_half_cases hq with rfl | ⟨w, rfl, hw⟩
  · rfl
  · exact absurd h.symm (hpole w hw)
  · exact absurd h (hpole z hz)
  · rw [Tm_pt, Tm_pt] at h
    have h1 := mul_left_cancel₀ hb0 h
    rw [div_eq_div_iff (hden z hz) (hden w hw)] at h1
    have h2 : (z - w) * (om a b - conj (om a b)) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [sub_eq_zero.1 h3]
    · exact absurd (sub_eq_zero.1 h3) hωω

theorem Tm_surj {a b w : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) (hw : ‖w‖ < 1) :
    ∃ z : ℂ, 0 < z.im ∧ Tm a b (pt z) = w := by
  obtain ⟨hω, -, -⟩ := om_facts ha hb hab
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
  set ω := om a b with hωd
  set u := w / b with hu
  have hun : ‖u‖ < 1 := by rw [hu, norm_div, hb, div_one]; exact hw
  have h1u : (1 : ℂ) - u ≠ 0 := by
    intro h
    rw [← sub_eq_zero.1 h, norm_one] at hun
    exact lt_irrefl 1 hun
  have hωω : ω - conj ω ≠ 0 := by
    intro h
    have := congrArg Complex.im (sub_eq_zero.1 h)
    rw [conj_im] at this
    linarith
  set z := (ω - conj ω * u) / (1 - u) with hz
  have e1 : z - ω = u * (ω - conj ω) / (1 - u) := by rw [hz]; field_simp; ring
  have e2 : z - conj ω = (ω - conj ω) / (1 - u) := by rw [hz]; field_simp; ring
  have him : z.im = ω.im * (1 - normSq u) / normSq (1 - u) := by
    rw [hz, Complex.div_im, ← sub_div]
    congr 1
    simp [Complex.normSq_apply]
    ring
  refine ⟨z, ?_, ?_⟩
  · rw [him]
    have hnu : normSq u < 1 := by
      rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
    exact div_pos (mul_pos hω (by linarith)) (normSq_pos.2 h1u)
  · rw [Tm_pt, ← hωd, e1, e2, div_div_div_cancel_right₀ h1u, mul_div_cancel_right₀ _ hωω, hu,
      mul_div_cancel₀ _ hb0]

theorem continuousOn_Tm {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    ContinuousOn (Tm a b) (closure half) := by
  obtain ⟨hω, -, -⟩ := om_facts ha hb hab
  set ω := om a b with hωd
  intro p hp
  rcases closure_half_cases hp with rfl | ⟨z, rfl, hz⟩
  · have hinf : Tendsto (fun z : ℂ => b * ((z - ω) / (z - conj ω))) (coclosedCompact ℂ) (𝓝 b) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      have h1 : Tendsto (fun z : ℂ => z - conj ω) (Bornology.cobounded ℂ)
          (Bornology.cobounded ℂ) := tendsto_sub_const_cobounded _
      have h2 : Tendsto (fun z : ℂ => (z - conj ω)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
        tendsto_inv₀_cobounded.comp h1
      have h3 : Tendsto (fun z : ℂ => b * (1 + (conj ω - ω) * (z - conj ω)⁻¹))
          (Bornology.cobounded ℂ) (𝓝 (b * (1 + (conj ω - ω) * 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul h2))
      rw [mul_zero, add_zero, mul_one] at h3
      refine h3.congr' ?_
      have hne : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z - conj ω ≠ 0 :=
        h1.eventually (Bornology.isBounded_def.1 (Bornology.isBounded_singleton (x := (0 : ℂ))))
      filter_upwards [hne] with z hz
      field_simp
      ring
    have hc : ContinuousAt (Tm a b) pole := by
      refine OnePoint.continuousAt_infty'.2 ?_
      exact hinf
    exact hc.continuousWithinAt
  · have hden : z - conj ω ≠ 0 := norm_pos_iff.1 (hω.trans_le (sub_conj_ne hω hz))
    have hc : ContinuousAt (Tm a b) (pt z) := by
      refine (OnePoint.continuousAt_coe (X := ℂ)).2 ?_
      show ContinuousAt (fun z => b * ((z - ω) / (z - conj ω))) z
      exact continuousAt_const.mul
        ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const) hden)
    exact hc.continuousWithinAt

theorem tendstoUniformlyOn_Tm {a b : ℂ} {an bn : ℕ → ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : a ≠ b) (han : ∀ n, ‖an n‖ = 1) (hbn : ∀ n, ‖bn n‖ = 1) (habn : ∀ n, an n ≠ bn n)
    (hat : Tendsto an atTop (𝓝 a)) (hbt : Tendsto bn atTop (𝓝 b)) :
    TendstoUniformlyOn (fun n => Tm (an n) (bn n)) (Tm a b) atTop (closure half) := by
  obtain ⟨hω, -, -⟩ := om_facts ha hb hab
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
  have homt : Tendsto (fun n => om (an n) (bn n)) atTop (𝓝 (om a b)) := by
    have hslit : -(a / b) ∈ slitPlane := by
      rw [mem_slitPlane_iff_arg]
      refine ⟨fun h => ?_, neg_ne_zero.2 (div_ne_zero ?_ hb0)⟩
      · have hu : ‖-(a / b)‖ = 1 := by rw [norm_neg, norm_div, ha, hb, div_one]
        have h1 := Complex.norm_mul_exp_arg_mul_I (-(a / b))
        rw [hu, h, ofReal_one, one_mul, Complex.exp_pi_mul_I] at h1
        exact hab ((div_eq_one_iff_eq hb0).1 (by linear_combination h1))
      · exact norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero)
    have h1 : Tendsto (fun n => arg (-(an n / bn n))) atTop (𝓝 (arg (-(a / b)))) :=
      (continuousAt_arg hslit).tendsto.comp (hat.div hbt hb0).neg
    exact (continuous_expo.tendsto _).comp ((h1.add_const π).div_const 2)
  set ω := om a b with hωd
  set ωn := fun n => om (an n) (bn n) with hωn
  have hΔ : Tendsto (fun n => ‖ωn n - ω‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 homt
  have hbd : Tendsto (fun n => ‖bn n - b‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hbt
  set C := 2 / (ω.im / 2) + 2 / (ω.im / 2 * ω.im) with hC
  have hsum : Tendsto (fun n => ‖bn n - b‖ + C * ‖ωn n - ω‖) atTop (𝓝 0) := by
    simpa using hbd.add (hΔ.const_mul C)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have him : ∀ᶠ n in atTop, ω.im / 2 < (ωn n).im :=
    ((Complex.continuous_im.tendsto _).comp homt).eventually (lt_mem_nhds (half_lt_self hω))
  filter_upwards [him, hsum.eventually (gt_mem_nhds hε)] with n hn1 hn2
  intro p hp
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ?_ hn2
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  rcases closure_half_cases hp with rfl | ⟨z, rfl, hz⟩
  · rw [Tm_pole, Tm_pole]
    exact le_add_of_nonneg_right (mul_nonneg hC0 (norm_nonneg _))
  have hω' : 0 < (ωn n).im := (half_pos hω).trans hn1
  have h1 : (ωn n).im ≤ ‖z - conj (ωn n)‖ := sub_conj_ne hω' hz
  have h2 : ω.im ≤ ‖z - conj ω‖ := sub_conj_ne hω hz
  have hd1 : z - conj (ωn n) ≠ 0 := norm_pos_iff.1 (hω'.trans_le h1)
  have hd2 : z - conj ω ≠ 0 := norm_pos_iff.1 (hω.trans_le h2)
  set Q := (z - ωn n) / (z - conj (ωn n)) with hQ
  set Q' := (z - ω) / (z - conj ω) with hQ'
  have hQ1 : ‖Q‖ ≤ 1 := by
    rw [hQ, norm_div, div_le_one (hω'.trans_le h1)]
    exact norm_sub_le_conj hω'.le hz
  have hQd : ‖Q - Q'‖ ≤ C * ‖ωn n - ω‖ := by
    set Δ := ωn n - ω with hΔd
    have e : Q - Q' = (conj Δ - Δ) / (z - conj (ωn n)) +
        (conj ω - ω) * conj Δ / ((z - conj (ωn n)) * (z - conj ω)) := by
      have e1 : ωn n = ω + Δ := by rw [hΔd]; ring
      have e2 : conj (ωn n) = conj ω + conj Δ := by rw [e1, map_add]
      rw [e2] at hd1
      rw [hQ, hQ', e2, e1]
      field_simp
      ring
    have n1 : ‖conj Δ - Δ‖ ≤ 2 * ‖Δ‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_conj]; linarith
    have n2 : ‖conj ω - ω‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have hn : ‖ω‖ = 1 := (om_facts ha hb hab).2.1
      rw [Complex.norm_conj, hn]; norm_num
    have m1 : ω.im / 2 ≤ ‖z - conj (ωn n)‖ := hn1.le.trans h1
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [hC, add_mul, norm_div, norm_div, norm_mul, norm_mul, Complex.norm_conj]
    refine add_le_add ?_ ?_
    · rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) n1 (half_pos hω) m1
    · rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right n2 (norm_nonneg _))
        (mul_pos (half_pos hω) hω) (mul_le_mul m1 h2 hω.le (norm_nonneg _))
  rw [Tm_pt, Tm_pt]
  show ‖bn n * Q - b * Q'‖ ≤ _
  have e : bn n * Q - b * Q' = (bn n - b) * Q + b * (Q - Q') := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hQ1
  · rw [norm_mul, hb, one_mul]
    exact hQd

/-! ### The strip chart built from a disk map -/

theorem chart_of_disk {G : Set ℂ} {U : Region} {Ψ : ℂ → ℂ}
    (hUr : IsRegion U) (hU : U ⊆ half) (hG : mC '' U = G)
    (hΨc : ContinuousOn Ψ (closedBall 0 1)) (hΨi : InjOn Ψ (closedBall 0 1))
    (hΨd : DifferentiableOn ℂ Ψ (ball 0 1)) (hΨim : Ψ '' ball 0 1 = G)
    (hΨsb : MapsTo Ψ (closedBall 0 1) (closedBall 0 1))
    {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) (hΨa : Ψ a = -1) (hΨb : Ψ b = 1) :
    StripChart (fun p => N7_4.cayley (Ψ (Tm a b p))) U (pt 0) pole := by
  set F : SphereMap := fun p => N7_4.cayley (Ψ (Tm a b p)) with hF
  have hTm := Tm_maps ha hb hab
  have hcont : ContinuousOn F (closure half) :=
    N7_4.continuousOn_cayley.comp (hΨc.comp (continuousOn_Tm ha hb hab) hTm) (hΨsb.comp hTm)
  have hGb : G ⊆ ball 0 1 := by
    rw [← hG]
    rintro _ ⟨p, hp, rfl⟩
    exact mem_ball_zero_iff.2 (norm_mC_lt (hU hp))
  have hTball : ∀ p ∈ half, Tm a b p ∈ ball (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact Tm_mem_ball ha hb hab hz
  have hinj : InjOn F (closure half) := by
    intro p hp q hq h
    have h1 : Ψ (Tm a b p) = Ψ (Tm a b q) := by
      have := congrArg mC h
      rwa [hF, mC_cayley (hΨsb (hTm hp)), mC_cayley (hΨsb (hTm hq))] at this
    exact Tm_injOn ha hb hab hp hq (hΨi (hTm hp) (hTm hq) h1)
  have hcU : ∀ w ∈ G, N7_4.cayley w ∈ U := by
    intro w hw
    rw [← hG] at hw
    obtain ⟨p, hp, rfl⟩ := hw
    rw [cayley_mC (subset_closure (hU hp))]; exact hp
  have hbij : BijOn F half U := by
    refine ⟨fun p hp => ?_, hinj.mono subset_closure, fun q hq => ?_⟩
    · exact hcU _ (hΨim ▸ mem_image_of_mem Ψ (hTball p hp))
    · have h1 : mC q ∈ Ψ '' ball 0 1 := hΨim.symm ▸ hG ▸ mem_image_of_mem mC hq
      obtain ⟨w, hw, he⟩ := h1
      obtain ⟨z, hz, he'⟩ := Tm_surj ha hb hab (mem_ball_zero_iff.1 hw)
      refine ⟨pt z, ⟨z, hz, rfl⟩, ?_⟩
      show N7_4.cayley (Ψ (Tm a b (pt z))) = q
      rw [he', he, cayley_mC (subset_closure (hU hq))]
  have hhalf : IsRegion half := N9_3.isRegion_half
  have hdiff : ∀ z, pt z ∈ half → F (pt z) ≠ pole → DifferentiableAt ℂ (localCoord F) z := by
    intro z hz _
    obtain ⟨z', hz', he⟩ := hz
    have hzz : z' = z := OnePoint.coe_injective he
    rw [hzz] at hz'
    have hzi : 0 < z.im := hz'
    have hω := (om_facts ha hb hab).1
    set m : ℂ → ℂ := fun w => b * ((w - om a b) / (w - conj (om a b))) with hm
    have hHo : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hev : ∀ᶠ w in 𝓝 z, localCoord F w = N7_4.cayleyℂ (Ψ (m w)) := by
      filter_upwards [hHo.mem_nhds hzi] with w hw
      have h1 : Ψ (m w) ∈ G := hΨim ▸ mem_image_of_mem Ψ (Tm_mem_ball ha hb hab hw)
      have h2 : Ψ (m w) ≠ 1 := by
        intro h
        have := mem_ball_zero_iff.1 (hGb h1)
        rw [h, norm_one] at this
        exact lt_irrefl 1 this
      show value (N7_4.cayley (Ψ (m w))) = _
      rw [N7_4.cayley, if_neg h2]
      rfl
    have hden : z - conj (om a b) ≠ 0 := norm_pos_iff.1 (hω.trans_le (sub_conj_ne hω hzi.le))
    have hmd : DifferentiableAt ℂ m z :=
      ((differentiableAt_id.sub_const (om a b)).div
        (differentiableAt_id.sub_const (conj (om a b))) hden).const_mul b
    have hmb : m z ∈ ball (0 : ℂ) 1 := Tm_mem_ball ha hb hab hzi
    have hΨd' : DifferentiableAt ℂ Ψ (m z) := hΨd.differentiableAt (isOpen_ball.mem_nhds hmb)
    have h1 : (1 : ℂ) - Ψ (m z) ≠ 0 := by
      intro h
      have h2 := mem_ball_zero_iff.1 (hGb (hΨim ▸ mem_image_of_mem Ψ hmb))
      rw [← sub_eq_zero.1 h, norm_one] at h2
      exact lt_irrefl 1 h2
    have hcd : DifferentiableAt ℂ N7_4.cayleyℂ (Ψ (m z)) := by
      unfold N7_4.cayleyℂ
      exact (((differentiableAt_const _).add differentiableAt_id).const_mul I).div
        ((differentiableAt_const _).sub differentiableAt_id) h1
    exact (hcd.comp z (hΨd'.comp z hmd)).congr_of_eventuallyEq
      (show localCoord F =ᶠ[𝓝 z] N7_4.cayleyℂ ∘ (Ψ ∘ m) from hev)
  refine ⟨⟨⟨⟨hhalf, hUr, hbij, hcont.mono subset_closure, hdiff⟩, hcont⟩, ?_, ?_⟩, hinj⟩
  · show N7_4.cayley (Ψ (Tm a b (pt 0))) = pt 0
    rw [Tm_zero ha hb hab, hΨa, ← mC_zero, cayley_mC pt_zero_mem_closure_half]
  · show N7_4.cayley (Ψ (Tm a b pole)) = pole
    rw [Tm_pole, hΨb]
    simp [N7_4.cayley]

/-! ### Uniform convergence helpers -/

theorem tendstoUniformlyOn_comp' {α β γ : Type*} [PseudoMetricSpace β] [PseudoMetricSpace γ]
    {f : β → γ} {K : Set β} {F : ℕ → α → β} {G : α → β} {s : Set α} (hf : UniformContinuousOn f K)
    (hF : ∀ n, MapsTo (F n) s K) (hG : MapsTo G s K) (h : TendstoUniformlyOn F G atTop s) :
    TendstoUniformlyOn (fun n x => f (F n x)) (fun x => f (G x)) atTop s := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hf ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h δ hδ] with n hn x hx
  exact hd _ (hG hx) _ (hF n hx) (hn x hx)

theorem tendsto_preimage {Φ : ℂ → ℂ} (hΦc : ContinuousOn Φ (closedBall 0 1))
    (hΦi : InjOn Φ (closedBall 0 1)) {Ψ : ℕ → ℂ → ℂ}
    (hu : TendstoUniformlyOn Ψ Φ atTop (closedBall 0 1)) {x : ℕ → ℂ} {a : ℂ}
    (ha : a ∈ sphere (0 : ℂ) 1) (hx : ∀ n, x n ∈ sphere (0 : ℂ) 1) (he : ∀ n, Ψ n (x n) = Φ a) :
    Tendsto x atTop (𝓝 a) := by
  have hs : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  set h : ℂ → ℂ := Function.invFunOn Φ (sphere 0 1) with hh
  have hleft : ∀ z ∈ sphere (0 : ℂ) 1, h (Φ z) = z := fun z hz =>
    (hΦi.mono hs).leftInvOn_invFunOn hz
  have hc : ContinuousOn h (Φ '' sphere 0 1) := by
    refine continuousOn_leftInv (isCompact_sphere (0 : ℂ) 1) (hΦc.mono hs) ?_ ?_ hleft
    · rintro _ ⟨z, hz, rfl⟩; rw [hleft z hz]; exact hz
    · rintro _ ⟨z, hz, rfl⟩; rw [hleft z hz]
  have h1 : Tendsto (fun n => Φ (x n)) atTop (𝓝[Φ '' sphere 0 1] (Φ a)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => mem_image_of_mem _ (hx n)⟩
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with n hn
    have := hn (x n) (hs (hx n))
    rwa [he n] at this
  have h2 := (hc (Φ a) (mem_image_of_mem _ ha)).tendsto.comp h1
  rw [hleft a ha] at h2
  exact h2.congr fun n => hleft _ (hx n)

/-! ### The normalized disk map of the region between the walls -/

theorem exists_disk_map {G : Set ℂ} (hGo : IsOpen G) (hGc : IsConnected G) (hGb : G ⊆ ball 0 1)
    {γ : ℂ → ℂ} (hγc : ContinuousOn γ (sphere 0 1)) (hγi : InjOn γ (sphere 0 1))
    (hγfr : γ '' sphere 0 1 = frontier G) :
    ∃ Φ : ℂ → ℂ, ContinuousOn Φ (closedBall 0 1) ∧ InjOn Φ (closedBall 0 1) ∧
      DifferentiableOn ℂ Φ (ball 0 1) ∧ Φ '' ball 0 1 = G ∧ Φ '' sphere 0 1 = frontier G ∧
      0 < deriv Φ 0 := by
  obtain ⟨w0, hw0⟩ := hGc.nonempty
  set τ : ℂ → ℂ := fun z => z - w0 with hτ
  have hτh : τ '' G = Homeomorph.subRight w0 '' G := rfl
  have hτc : Continuous τ := by rw [hτ]; fun_prop
  have hfr : frontier (τ '' G) = τ '' frontier G := ((Homeomorph.subRight w0).image_frontier G).symm
  have hbd : τ '' G ⊆ ball 0 2 := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := mem_ball_zero_iff.1 (hGb hz)
    have h2 := mem_ball_zero_iff.1 (hGb hw0)
    refine mem_ball_zero_iff.2 ?_
    have := norm_sub_le z w0
    show ‖z - w0‖ < 2
    linarith
  have hJ : IsJordanCurve (frontier (τ '' G)) := by
    refine ⟨fun z => τ (γ z), hτc.comp_continuousOn hγc,
      fun a ha b hb h => hγi ha hb (sub_left_injective h), ?_⟩
    rw [hfr, ← hγfr, image_image]
  obtain ⟨φ, hφc, hφi, hφd, hφ0, hφ', hφim, hφfr⟩ := N8_2Jordan.exists_normalized_jordan
    (U := τ '' G) (hτh ▸ (Homeomorph.subRight w0).isOpenMap _ hGo)
    (hGc.isPreconnected.image _ hτc.continuousOn) ⟨w0, hw0, sub_self w0⟩
    (isBounded_ball.subset hbd) hJ
  have hback : ∀ s : Set ℂ, (fun z => z + w0) '' (τ '' s) = s := fun s => by
    rw [image_image]; simp [hτ]
  refine ⟨fun z => φ z + w0, hφc.add continuousOn_const,
    fun a ha b hb h => hφi ha hb (add_right_cancel h), hφd.add_const w0, ?_, ?_, ?_⟩
  · rw [← hback G, ← hφim, image_image]
  · rw [← hback (frontier G), ← hfr, ← hφfr, image_image]
  · rw [deriv_add_const]; exact hφ'

/-! ### Safe shields -/

theorem onSphere_sub {p : Pocket} {c : Curve} (h : p.ofChord c) : onSphere p.dom ⊆ half := by
  obtain ⟨z, -, e⟩ := h.2.2.2.1
  refine image_mono ?_
  rw [e]
  exact (connectedComponentIn_subset _ _).trans diff_subset

theorem exists_chart {S : Shields} (h : N9_4.SafeShields S) :
    ∃ U g, IsBetween S.1 S.2 U g ∧ U ⊆ half := by
  obtain ⟨hs1, hh1, hfree, hs2, hh2, hsub, hdisj⟩ := h
  obtain ⟨hF, hFL, hB⟩ := N7_4.isBetween_composite hs1 hh1 hfree hs2 hh2 hsub hdisj
  refine ⟨_, _, hB, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have h1 := N3_2.Free.spec hF
  have h2 := N7_4.FreeLeft.spec hFL
  have hp' := onSphere_sub h2.1 hp
  have hst := h1.1.2.2.2.2.1
  exact onSphere_sub h1.1 (hst.1.1.1.2.2.1.mapsTo hp')

/-- A raw curve read through a time change. -/
def rp (c : RawCurve) (e : unitInterval ≃o unitInterval) : RawCurve :=
  c.comp ⟨e, e.toHomeomorph.continuous⟩

theorem rp_apply (c : RawCurve) (e : unitInterval ≃o unitInterval) (u : unitInterval) :
    rp c e u = c (e u) := rfl

theorem range_rp (c : Curve) (e : unitInterval ≃o unitInterval) : range (rp c.rep e) = c.trace := by
  have h1 : range (rp c.rep e) = range c.rep := e.surjective.range_comp c.rep
  rw [h1]
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact ⟨u.1, u.2, CurveMeas.run_rep c u.2⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, (CurveMeas.run_rep c ht).symm⟩

theorem walls_of_safe {S : Shields} (h : N9_4.SafeShields S)
    (e e' : unitInterval ≃o unitInterval) : Walls (rp S.1.rep e) (rp S.2.rep e') := by
  obtain ⟨hs1, hh1, -, hs2, hh2, -, hdisj⟩ := h
  have h0 : ∀ e : unitInterval ≃o unitInterval, e 0 = 0 := fun e => map_bot e
  have h1 : ∀ e : unitInterval ≃o unitInterval, e 1 = 1 := fun e => map_top e
  have hrun : ∀ (c : Curve) (u : unitInterval), c.rep u = c.run u.1 := fun c u =>
    (CurveMeas.run_rep c u.2).symm
  have hcl : ∀ (c : Curve), halfChord c → ∀ u, c.rep u ∈ closure half := fun c hc u =>
    hc.2.2 (N17_2Chart.rep_mem_trace c u)
  have hopen : ∀ (c : Curve) (e : unitInterval ≃o unitInterval) (s : unitInterval), s ≠ 0 →
      s ≠ 1 → c.rep (e s) ∈ c.openTrace := by
    intro c e s hs0 hs1
    refine ⟨(e s).1, ⟨?_, ?_⟩, (hrun c _).symm⟩
    · refine lt_of_le_of_ne (e s).2.1 fun h => hs0 (e.injective ?_)
      rw [h0]; exact Subtype.ext h.symm
    · refine lt_of_le_of_ne (e s).2.2 fun h => hs1 (e.injective ?_)
      rw [h1]; exact Subtype.ext h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun u => hcl _ hh1 _, fun u => hcl _ hh2 _, ?_⟩
  · rw [rp_apply, h0, hrun]; exact hh1.1
  · rw [rp_apply, h1, hrun]; exact hh1.2.1
  · rw [rp_apply, h0, hrun]; exact hh2.1
  · rw [rp_apply, h1, hrun]; exact hh2.2.1
  · exact (N74_1Ray.injective_rep hs1).comp e.injective
  · exact (N74_1Ray.injective_rep hs2).comp e'.injective
  · intro s t hs0 hs1 ht0 ht1 he
    have a := hopen S.1 e s hs0 hs1
    have b := hopen S.2 e' t ht0 ht1
    rw [rp_apply, rp_apply] at he
    exact Set.disjoint_left.1 hdisj a (he ▸ b)

theorem isBetween_of_stripChart {L R : Curve} {U : Region} {g F : SphereMap}
    (hB : IsBetween L R U g) (hL0 : L.start = pt 0) (hL1 : L.finish = pole)
    (hF : StripChart F U (pt 0) pole) : IsBetween L R U F := by
  obtain ⟨hstrip, hR0, hR1, hbl, hbr⟩ := hB
  rw [hL0, hL1] at hstrip
  obtain ⟨a, ha, he⟩ := N17_2Chart.stripChart_unique (ChartChoice.pole_not_mem hstrip) hF hstrip
  have hbank : ∀ s : Side, bank F s = bank g s := by
    intro s
    have hsub : s.physicalRay ⊆ closure half := by
      rintro _ ⟨t, -, rfl⟩
      exact N9_8.realPt_mem_closure_half t
    show F '' s.physicalRay = g '' s.physicalRay
    rw [(he.mono hsub).image_eq, image_comp, PocketExist.image_dil_ray ha]
  exact ⟨by rw [hL0, hL1]; exact hF, hR0, hR1, (hbank .left).trans hbl, (hbank .right).trans hbr⟩

/-! ### The redraw integral is continuous -/

attribute [local instance] CurveBorel.sphMetric

theorem tendsto_hl {f g : RawCurve} (W : Walls f g) {fn gn : ℕ → RawCurve}
    (Wn : ∀ n, Walls (fn n) (gn n))
    (hf : TendstoUniformly (fun n u => fn n u) (fun u => f u) atTop)
    (hg : TendstoUniformly (fun n u => gn n u) (fun u => g u) atTop) :
    TendstoUniformly (fun n => loop (fn n) (gn n)) (loop f g) atTop := by
  have hmC : UniformContinuousOn mC (closure half) :=
    isClosed_closure.isCompact.uniformContinuousOn_of_continuous continuousOn_mC
  have key : TendstoUniformly (fun n => hl (fn n) (gn n)) (hl f g) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hmC ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hf δ hδ,
      Metric.tendstoUniformly_iff.1 hg δ hδ] with n h1 h2 α
    unfold hl
    split_ifs
    · exact hd _ (W.fc _) _ ((Wn n).fc _) (h1 _)
    · exact hd _ (W.gc _) _ ((Wn n).gc _) (h2 _)
  exact key.comp fun z => arg (-z) + π

theorem tendsto_rp {c : Curve} {cn : ℕ → Curve} (h : Tendsto cn atTop (𝓝 c)) :
    ∃ e : ℕ → unitInterval ≃o unitInterval,
      TendstoUniformly (fun n u => rp (cn n).rep (e n) u) (fun u => c.rep u) atTop := by
  rw [N74_1Scale.curveTopology_eq] at h
  have hex : ∀ n : ℕ, ∃ e, CurveBorel.mc c.rep (cn n).rep e < dist c (cn n) + 1 / ((n : ℝ) + 1) := by
    intro n
    refine CurveBorel.exists_mc_lt ?_
    rw [← CurveBorel.dist_ofRaw, CurveMeas.ofRaw_rep, CurveMeas.ofRaw_rep]
    exact lt_add_of_pos_right _ (by positivity)
  choose e he using hex
  refine ⟨e, Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
  have h1 : Tendsto (fun n : ℕ => dist c (cn n) + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => dist c (cn n)) atTop (𝓝 0) := by
      simpa only [dist_comm] using tendsto_iff_dist_tendsto_zero.1 h
    simpa using h2.add tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn u
  calc dist (c.rep u) (rp (cn n).rep (e n) u)
      ≤ sdist (c.rep u) ((cn n).rep (e n u)) := CurveBorel.dist_le_sdist _ _
    _ ≤ CurveBorel.mc c.rep (cn n).rep (e n) := CurveBorel.le_mc _ _ _ _
    _ < ε := (he n).trans hn

theorem tendsto_map {c : Curve} (hc : c.trace ⊆ closure half) {Fn : ℕ → SphereMap} {F : SphereMap}
    (hFn : ∀ n, ContinuousOn (Fn n) (closure half)) (hF : ContinuousOn F (closure half))
    (hu : TendstoUniformlyOn Fn F atTop (closure half)) :
    Tendsto (fun n => c.map (Fn n)) atTop (𝓝 (c.map F)) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hm : ∀ u, c.rep u ∈ closure half := fun u => hc (N17_2Chart.rep_mem_trace c u)
  rw [N74_1Scale.curveTopology_eq]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε' : 0 < ε / π := div_pos hε Real.pi_pos
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu (ε / π) hε'] with n hn
  rw [N17_2Chart.map_eq hK hc (hFn n), N17_2Chart.map_eq hK hc hF, CurveBorel.dist_ofRaw]
  refine lt_of_le_of_lt ((CurveBorel.matchCost_le_mc _ _ (OrderIso.refl _)).trans
    (CurveBorel.mc_le _ _ _ (r := π / 2 * (ε / π)) fun u => ?_)) ?_
  · refine (CurveBorel.sdist_le_dist _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    show dist (Fn n (c.rep u)) (F (c.rep u)) ≤ ε / π
    rw [dist_comm]
    exact (hn _ (hm u)).le
  · have e : π / 2 * (ε / π) = ε / 2 := by field_simp
    rw [e]; exact half_lt_self hε

end

end IGBlueprint.Lib.N9_4Redraw

namespace IGBlueprint.Lib.N9_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N9_4Redraw

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric
attribute [-instance] IGBlueprint.curveTopology

/-- The redraw integral depends continuously on the two shields. -/
theorem redrawCont {k : ℝ} (hk : ordinary k) : RedrawCont k := by
  intro Φ hΦ hΦb S Sn hS hSn hlim
  obtain ⟨C, hC⟩ := hΦb
  set μ := adjLaw k (avoid k) (avoid k) with hμ
  have hμp : IsProbabilityMeasure μ :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (N3_2.ordered_adj _ _)
  have htr : ∀ᵐ c ∂μ, c.trace ⊆ closure half := N3_2.ae_trace hk.1 (N3_2.ordered_adj _ _)
  have hdil := ChartChoice.adjLaw_dil hk.1 (avoid k) (avoid k)
  -- time changes under which the walls converge uniformly
  have h1 : @Filter.Tendsto ℕ Curve (fun n => (Sn n).1) atTop
      (@nhds Curve IGBlueprint.curveTopology S.1) := by
    rw [N74_1Scale.curveTopology_eq]; exact hlim.fst_nhds
  obtain ⟨e, he⟩ := tendsto_rp (c := S.1) (cn := fun n => (Sn n).1) h1
  have h2 : @Filter.Tendsto ℕ Curve (fun n => (Sn n).2) atTop
      (@nhds Curve IGBlueprint.curveTopology S.2) := by
    rw [N74_1Scale.curveTopology_eq]; exact hlim.snd_nhds
  obtain ⟨e', he'⟩ := tendsto_rp (c := S.2) (cn := fun n => (Sn n).2) h2
  set f := rp S.1.rep (OrderIso.refl _) with hf
  set g := rp S.2.rep (OrderIso.refl _) with hg
  set fn := fun n => rp (Sn n).1.rep (e n) with hfn
  set gn := fun n => rp (Sn n).2.rep (e' n) with hgn
  have W : N9_4Redraw.Walls f g := walls_of_safe hS _ _
  have Wn : ∀ n, N9_4Redraw.Walls (fn n) (gn n) := fun n => walls_of_safe (hSn n) _ _
  -- the regions in the disk
  obtain ⟨U, h0, hB, hU⟩ := exists_chart hS
  choose Un h0n hBn hUn using fun n => exists_chart (hSn n)
  obtain ⟨hGo, hGc, hGb, hGfr⟩ := chart_facts hB hU (f := f) (f' := g) (range_rp _ _)
    (range_rp _ _) hS.2.1.1 hS.2.1.2.1
  have hGn := fun n => chart_facts (hBn n) (hUn n) (f := fn n) (f' := gn n) (range_rp _ _)
    (range_rp _ _) (hSn n).2.1.1 (hSn n).2.1.2.1
  have hloop : TendstoUniformly (fun n => loop (fn n) (gn n)) (loop f g) atTop :=
    tendsto_hl W Wn he he'
  obtain ⟨Φ0, hΦc, hΦi, hΦd, hΦim, hΦfr, hΦ'⟩ := exists_disk_map hGo hGc hGb
    (continuousOn_loop W) (injOn_loop W) (by rw [image_loop W, hGfr])
  have hsc : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  -- reparametrize the loops by the boundary values of the limit map
  set θ : ℂ → ℂ := fun x => Function.invFunOn (loop f g) (sphere 0 1) (Φ0 x) with hθ
  have hmem : ∀ x ∈ sphere (0 : ℂ) 1, Φ0 x ∈ loop f g '' sphere 0 1 := fun x hx => by
    rw [image_loop W, ← hGfr, ← hΦfr]; exact mem_image_of_mem _ hx
  have hθS : MapsTo θ (sphere 0 1) (sphere 0 1) := fun x hx =>
    Function.invFunOn_mem (hmem x hx)
  have hθe : ∀ x ∈ sphere (0 : ℂ) 1, loop f g (θ x) = Φ0 x := fun x hx =>
    Function.invFunOn_eq (hmem x hx)
  have hleft : ∀ z ∈ sphere (0 : ℂ) 1,
      Function.invFunOn (loop f g) (sphere 0 1) (loop f g z) = z := fun z hz =>
    (injOn_loop W).leftInvOn_invFunOn hz
  have hθc : ContinuousOn θ (sphere 0 1) := by
    have hinv : ContinuousOn (Function.invFunOn (loop f g) (sphere 0 1))
        (loop f g '' sphere 0 1) := by
      refine continuousOn_leftInv (isCompact_sphere (0 : ℂ) 1) (continuousOn_loop W) ?_ ?_ hleft
      · rintro _ ⟨z, hz, rfl⟩; rw [hleft z hz]; exact hz
      · rintro _ ⟨z, hz, rfl⟩; rw [hleft z hz]
    exact hinv.comp (hΦc.mono hsc) hmem
  have hθi : InjOn θ (sphere 0 1) := fun x hx y hy h => hΦi (hsc hx) (hsc hy)
    (by rw [← hθe x hx, ← hθe y hy, h])
  have hθim : θ '' sphere 0 1 = sphere 0 1 := by
    refine Subset.antisymm hθS.image_subset fun z hz => ?_
    have h1 : loop f g z ∈ Φ0 '' sphere 0 1 := by
      rw [hΦfr, hGfr, ← image_loop W]; exact mem_image_of_mem _ hz
    obtain ⟨x, hx, hxe⟩ := h1
    refine ⟨x, hx, ?_⟩
    show Function.invFunOn (loop f g) (sphere 0 1) (Φ0 x) = z
    rw [hxe, hleft z hz]
  set γ := fun n x => loop (fn n) (gn n) (θ x) with hγ
  have hγu : TendstoUniformlyOn γ Φ0 atTop (sphere 0 1) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.1 hloop ε hε] with n hn x hx
    rw [← hθe x hx]; exact hn (θ x)
  have hγim : ∀ n, γ n '' sphere 0 1 = frontier (mC '' Un n) := fun n => by
    have h1 : γ n '' sphere 0 1 = loop (fn n) (gn n) '' (θ '' sphere 0 1) := by
      rw [image_image]
    rw [h1, hθim, image_loop (Wn n), (hGn n).2.2.2]
  obtain ⟨N, Ψ, hΨ, hΨu⟩ := tendsto_riemann hΦc hΦi hΦd hΦim hGo hGc hGb hΦ' hΦfr
    (Gn := fun n => mC '' Un n) (fun n => (hGn n).1) (fun n => (hGn n).2.1)
    (fun n => (hGn n).2.2.1) (γ := γ)
    (fun n => (continuousOn_loop (Wn n)).comp hθc hθS)
    (fun n x hx y hy h => hθi hx hy (injOn_loop (Wn n) (hθS hx) (hθS hy) h)) hγim hγu
  -- the preimages of the two marked boundary points
  have hmark : ∀ (f g : RawCurve), N9_4Redraw.Walls f g → (-1 : ℂ) ∈ mC '' (range f ∪ range g) ∧
      (1 : ℂ) ∈ mC '' (range f ∪ range g) := fun f g W =>
    ⟨⟨pt 0, Or.inl ⟨0, W.f0⟩, mC_zero⟩, ⟨pole, Or.inl ⟨1, W.f1⟩, mC_pole⟩⟩
  have hm1 : (-1 : ℂ) ∈ Φ0 '' sphere 0 1 := by rw [hΦfr, hGfr]; exact (hmark f g W).1
  have h1m : (1 : ℂ) ∈ Φ0 '' sphere 0 1 := by rw [hΦfr, hGfr]; exact (hmark f g W).2
  obtain ⟨a, ha, haΦ⟩ := hm1
  obtain ⟨b, hb, hbΦ⟩ := h1m
  have han : ∀ n, ∃ x ∈ sphere (0 : ℂ) 1, Ψ n x = -1 := fun n => by
    have : (-1 : ℂ) ∈ Ψ n '' sphere 0 1 := by
      rw [(hΨ n).2.2.2.2, (hGn (n + N)).2.2.2]; exact (hmark _ _ (Wn (n + N))).1
    exact this
  have hbn : ∀ n, ∃ x ∈ sphere (0 : ℂ) 1, Ψ n x = 1 := fun n => by
    have : (1 : ℂ) ∈ Ψ n '' sphere 0 1 := by
      rw [(hΨ n).2.2.2.2, (hGn (n + N)).2.2.2]; exact (hmark _ _ (Wn (n + N))).2
    exact this
  choose an han hanΨ using han
  choose bn hbn hbnΨ using hbn
  have hat : Tendsto an atTop (𝓝 a) :=
    tendsto_preimage hΦc hΦi hΨu ha han fun n => (hanΨ n).trans haΦ.symm
  have hbt : Tendsto bn atTop (𝓝 b) :=
    tendsto_preimage hΦc hΦi hΨu hb hbn fun n => (hbnΨ n).trans hbΦ.symm
  have hn1 : ∀ z ∈ sphere (0 : ℂ) 1, ‖z‖ = 1 := fun z hz => mem_sphere_zero_iff_norm.1 hz
  have hne1 : (-1 : ℂ) ≠ 1 := by norm_num
  have hab : a ≠ b := fun h => hne1 (by rw [← haΦ, ← hbΦ, h])
  have habn : ∀ n, an n ≠ bn n := fun n h => hne1 (by rw [← hanΨ n, ← hbnΨ n, h])
  -- the strip charts
  have hsb : ∀ (Ψ : ℂ → ℂ) (G : Set ℂ), ContinuousOn Ψ (closedBall 0 1) → Ψ '' ball 0 1 = G →
      G ⊆ ball 0 1 → MapsTo Ψ (closedBall 0 1) (closedBall 0 1) := by
    intro Ψ G hc him hG z hz
    have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
    have h1 : Ψ '' closure (ball 0 1) ⊆ closure (Ψ '' ball 0 1) :=
      (hcl ▸ hc).image_closure
    have h2 := h1 (mem_image_of_mem Ψ (hcl.symm ▸ hz))
    rw [him] at h2
    exact closure_ball_subset_closedBall (closure_mono hG h2)
  set F : SphereMap := fun p => N7_4.cayley (Φ0 (Tm a b p)) with hF
  set Fn : ℕ → SphereMap := fun n p => N7_4.cayley (Ψ n (Tm (an n) (bn n) p)) with hFn
  have hUr : IsRegion U := hB.1.1.1.1.2.1
  have hΦsb := hsb Φ0 _ hΦc hΦim hGb
  have hΨsb := fun n => hsb (Ψ n) _ (hΨ n).1 (hΨ n).2.2.2.1 (hGn (n + N)).2.2.1
  have hstrip : StripChart F U (pt 0) pole :=
    chart_of_disk hUr hU rfl hΦc hΦi hΦd hΦim hΦsb (hn1 a ha) (hn1 b hb) hab haΦ hbΦ
  have hstripn : ∀ n, StripChart (Fn n) (Un (n + N)) (pt 0) pole := fun n =>
    chart_of_disk (hBn (n + N)).1.1.1.1.2.1 (hUn (n + N)) rfl (hΨ n).1 (hΨ n).2.1 (hΨ n).2.2.1
      (hΨ n).2.2.2.1 (hΨsb n) (hn1 _ (han n)) (hn1 _ (hbn n)) (habn n) (hanΨ n) (hbnΨ n)
  have hbet : IsBetween S.1 S.2 U F := isBetween_of_stripChart hB hS.2.1.1 hS.2.1.2.1 hstrip
  have hbetn : ∀ n, IsBetween (Sn (n + N)).1 (Sn (n + N)).2 (Un (n + N)) (Fn n) := fun n =>
    isBetween_of_stripChart (hBn (n + N)) (hSn _).2.1.1 (hSn _).2.1.2.1 (hstripn n)
  have hFc : ContinuousOn F (closure half) := hstrip.1.1.2
  have hFnc : ∀ n, ContinuousOn (Fn n) (closure half) := fun n => (hstripn n).1.1.2
  -- uniform convergence of the charts
  have hFu : TendstoUniformlyOn Fn F atTop (closure half) := by
    have h1 := tendstoUniformlyOn_Tm (hn1 a ha) (hn1 b hb) hab (fun n => hn1 _ (han n))
      (fun n => hn1 _ (hbn n)) habn hat hbt
    have hTm := Tm_maps (hn1 a ha) (hn1 b hb) hab
    have hTmn := fun n => Tm_maps (hn1 _ (han n)) (hn1 _ (hbn n)) (habn n)
    have hΦu : UniformContinuousOn Φ0 (closedBall 0 1) :=
      (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hΦc
    have h2 : TendstoUniformlyOn (fun n p => Ψ n (Tm (an n) (bn n) p))
        (fun p => Φ0 (Tm a b p)) atTop (closure half) := by
      have h3 := tendstoUniformlyOn_comp' hΦu hTmn hTm h1
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 h3 (ε / 2) (half_pos hε),
        Metric.tendstoUniformlyOn_iff.1 hΨu (ε / 2) (half_pos hε)] with n h4 h5 p hp
      have := dist_triangle (Φ0 (Tm a b p)) (Φ0 (Tm (an n) (bn n) p))
        (Ψ n (Tm (an n) (bn n) p))
      have := h4 p hp
      have := h5 _ (hTmn n hp)
      linarith
    have hcu : UniformContinuousOn N7_4.cayley (closedBall 0 1) :=
      (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous N7_4.continuousOn_cayley
    exact tendstoUniformlyOn_comp' hcu (fun n p hp => hΨsb n (hTmn n hp))
      (fun p hp => hΦsb (hTm hp)) h2
  -- conclude
  have hΦsl : ∀ T : Shields, Continuous fun c : Curve => Φ (T, c) := fun T =>
    hΦ.comp (Continuous.prodMk_right T)
  have hint : ∀ (T : Shields) (V : Region) (G : SphereMap), IsBetween T.1 T.2 V G →
      T.1.start = pt 0 → T.1.finish = pole → ContinuousOn G (closure half) →
      ∫ c, Φ (T, c) ∂betweenLaw T.1 T.2 μ = ∫ c, Φ (T, c.map G) ∂μ := by
    intro T V G hBT hT0 hT1 hGc
    rw [N7_4.betweenLaw_eq_inChart hT0 hT1 hBT hdil htr]
    exact integral_map (N17_2Chart.aemeasurable_map isClosed_closure.isCompact hGc htr)
      (hΦsl T).aestronglyMeasurable
  rw [← tendsto_add_atTop_iff_nat N, hint S U F hbet hS.2.1.1 hS.2.1.2.1 hFc]
  have e1 : ∀ n, ∫ c, Φ (Sn (n + N), c) ∂betweenLaw (Sn (n + N)).1 (Sn (n + N)).2 μ
      = ∫ c, Φ (Sn (n + N), c.map (Fn n)) ∂μ := fun n =>
    hint _ _ _ (hbetn n) (hSn _).2.1.1 (hSn _).2.1.2.1 (hFnc n)
  simp only [e1]
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun c => ?_) ?_
  · exact ((hΦsl _).aestronglyMeasurable).comp_aemeasurable
      (N17_2Chart.aemeasurable_map isClosed_closure.isCompact (hFnc n) htr)
  · rw [Real.norm_eq_abs]; exact hC _
  · filter_upwards [htr] with c hc
    exact (hΦ.tendsto _).comp
      (((tendsto_add_atTop_iff_nat N).2 hlim).prodMk_nhds
        (by
          have h := tendsto_map hc hFnc hFc hFu
          rw [N74_1Scale.curveTopology_eq] at h
          exact h))

end IGBlueprint.Lib.N9_4
