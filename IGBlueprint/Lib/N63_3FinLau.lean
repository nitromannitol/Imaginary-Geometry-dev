import IGBlueprint.Lib.N63_6FinMks
import IGBlueprint.Lib.N63_6FinPas
import IGBlueprint.Lib.N63_6FinSlt
import IGBlueprint.Lib.N63_6FinTwo
import IGBlueprint.Lib.N4_1Refl
import IGBlueprint.Lib.N14_1LiftAgreement
import IGBlueprint.Lib.N4_6ReceiverSample

/-!
# Node 63.3: one graph for all launches on a flared nest

`exists_dbl`: the symmetric Riemann map `M` of the double of a flared window. `Lch`: what is used of a launch on a flared nest. `ext_sym`:
its embedding, seen through `M`, extends to a symmetric chart. `seg_eq`: two launches whose paths follow each other in these charts have
the same segment.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_6Fin (lft hd Follow Sym to_sym of_sym)
open IGBlueprint.Lib.N4_6Flare IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N6_3Nest

variable {c m h R : ℝ} {hm : 0 ≤ m} {hh : 0 < h}

theorem flare_conj (z : ℂ) : flareHomeo c m h hm hh (conj z) = conj (flareHomeo c m h hm hh z) := by
  show ((c+(1+m*|(conj z).im|)*(conj z).re : ℝ) : ℂ) + ((h*(conj z).im : ℝ) : ℂ)*I = conj (((c+(1+m*|z.im|)*z.re : ℝ) : ℂ) + ((h*z.im : ℝ) : ℂ)*I)
  apply Complex.ext <;> simp

/-- **The symmetric Riemann map of the double of a flared window.** -/
theorem exists_dbl (h1 : c - R < 0) (h2 : 0 < c + R) : ∃ M : ℂ → ℂ, N5_2Fin.Sym 1 M ∧
    ∀ w, (∃ z ∈ ball (0:ℂ) 1, M z = w) ↔ w ∈ flareHomeo c m h hm hh '' ball 0 R := by
  set F := flareHomeo c m h hm hh with hF
  have hR : 0 < R := by linarith
  have ho : IsOpen (F '' ball 0 R) := F.isOpenMap _ isOpen_ball
  have hcv : Convex ℝ (ball (0:ℂ) R) := convex_ball _ _
  have hsc : IsSimplyConnected (F '' ball 0 R) := by
    rw [F.isSimplyConnected_image]
    have := hcv.contractibleSpace ⟨0, mem_ball_self hR⟩
    change SimplyConnectedSpace (ball (0:ℂ) R)
    infer_instance
  have hne : F '' ball 0 R ≠ univ := fun h => by
    have h3 : F (2 * R) ∈ F '' ball 0 R := h ▸ mem_univ _
    obtain ⟨z, hz, e⟩ := h3
    rw [F.injective e, mem_ball_zero_iff] at hz
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hR] at hz
    norm_num at hz; linarith
  have h0 : (0:ℂ) ∈ F '' ball 0 R := by
    refine ⟨((-c : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
    · rw [hF, flareHomeo_eq (by simp), flare_real]; simp
  have hs : MapsTo conj (F '' ball 0 R) (F '' ball 0 R) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨conj z, by rw [mem_ball_zero_iff, norm_conj]; exact mem_ball_zero_iff.1 hz, flare_conj z⟩
  obtain ⟨M, ⟨m1, m2, m3⟩, m4, m5, m6, m7⟩ := N62_4.symmetric_disk ho (hcv.isPreconnected.image _ F.continuous.continuousOn) hsc hne h0 hs
  refine ⟨M, ⟨one_pos, m4, m2, fun x hx => ?_, fun z hz h3 => N62_4.symmetric_disk_upper m4 m2 m6 m7 ⟨hz, h3⟩, m5⟩,
    fun w => ⟨fun ⟨z, hz, e⟩ => e ▸ m1 hz, fun hw => m3 hw⟩⟩
  have h3 := m7 x (N5_2Fin.Sym.mem_ball_real.2 hx)
  rw [conj_ofReal] at h3
  exact conj_eq_iff_im.1 h3.symm

/-- The symmetric map `M` of the middle window of a flared nest. -/
def Dbl (j : FlaredIndex) (M : ℂ → ℂ) : Prop := N5_2Fin.Sym 1 M ∧
  ∀ w, (∃ z ∈ ball (0:ℂ) 1, M z = w) ↔ w ∈ flareHomeo (j.1.1 : ℝ) (j.1.2.1 : ℝ) (j.1.2.2.1 : ℝ) j.2.1 j.2.2.1 '' ball 0 (j.1.2.2.2.2.1 : ℝ)

theorem exists_Dbl (j : FlaredIndex) : ∃ M, Dbl j M :=
  exists_dbl (by linarith [j.2.2.2.1, j.2.2.2.2.2.1]) (by linarith [j.2.2.2.2.1, j.2.2.2.2.2.1])

variable {j : FlaredIndex} {M : ℂ → ℂ}

abbrev hom (j : FlaredIndex) : ℂ ≃ₜ ℂ := flareHomeo (j.1.1 : ℝ) (j.1.2.1 : ℝ) (j.1.2.2.1 : ℝ) j.2.1 j.2.2.1

theorem pts_mid (j : FlaredIndex) : points (nest j).middle.inside = hom j '' halfDisk (j.1.2.2.2.2.1 : ℝ) := rfl

theorem pts_inn (j : FlaredIndex) : points (nest j).inner.inside = hom j '' halfDisk (j.1.2.2.2.1 : ℝ) := rfl

theorem sph_mid (j : FlaredIndex) : onSphere (nest j).middle.inside = pt '' (hom j '' halfDisk (j.1.2.2.2.2.1 : ℝ)) := rfl

theorem sph_inn (j : FlaredIndex) : onSphere (nest j).inner.inside = pt '' (hom j '' halfDisk (j.1.2.2.2.1 : ℝ)) := rfl

theorem Dbl.mid (D : Dbl j M) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (h : 0 < z.im) : M z ∈ points (nest j).middle.inside := by
  obtain ⟨y, hy, e⟩ := (D.2 _).1 ⟨z, hz, rfl⟩
  refine ⟨y, ⟨?_, hy⟩, e⟩
  have h1 := D.1.up z hz h
  rw [← e, flareHomeo_im] at h1
  exact pos_of_mul_pos_right h1 j.2.2.1.le

theorem Dbl.flat (D : Dbl j M) {x : ℝ} (hx : |x| < 1) : (M x).re ∈ Ioo (nest j).outer.l (nest j).outer.r ∧ M x = ((M x).re : ℂ) := by
  have e1 := D.1.real_eq hx
  refine ⟨?_, e1⟩
  obtain ⟨y, hy, e⟩ := (D.2 _).1 ⟨x, N5_2Fin.Sym.mem_ball_real.2 hx, rfl⟩
  have h1 := D.1.real x hx
  rw [← e, flareHomeo_im] at h1
  have h2 : y.im = 0 := (mul_eq_zero.1 h1).resolve_left j.2.2.1.ne'
  have h3 : y = (y.re : ℂ) := Complex.ext rfl (by simp [h2])
  have h4 : (M x).re = (j.1.1 : ℝ) + y.re := by
    rw [← e, h3, flareHomeo_eq (by simp), flare_real]; simp
  have h5 := mem_ball_zero_iff.1 hy
  rw [h3, norm_real, Real.norm_eq_abs, abs_lt] at h5
  have h6 := j.2.2.2.2.2.2
  rw [h4]
  constructor
  · show (j.1.1 : ℝ) - (j.1.2.2.2.2.2 : ℝ) < _; linarith [h5.1]
  · show _ < (j.1.1 : ℝ) + (j.1.2.2.2.2.2 : ℝ); linarith [h5.2]

theorem Dbl.im_nonneg (D : Dbl j M) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (h : 0 ≤ (M z).im) : 0 ≤ z.im :=
  N63_6Fin.im_of D.1 hz h

theorem Dbl.nonneg (D : Dbl j M) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (h : 0 ≤ z.im) : 0 ≤ (M z).im := by
  rcases h.eq_or_lt with h1 | h1
  · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h1])
    have hx : |z.re| < 1 := (abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
    rw [e, D.1.real _ hx]
  · exact (D.1.up z hz h1).le

theorem mid_out (j : FlaredIndex) : onSphere (nest j).middle.inside ⊆ onSphere (nest j).outer.inside := (nest_valid j).2.2.2.2.2.2.1

theorem pt_mem {U : Window} {z : ℂ} (h : pt z ∈ onSphere U) : z ∈ points U := by
  obtain ⟨y, hy, e⟩ := h; exact OnePoint.coe_injective e ▸ hy

theorem Dbl.cl (D : Dbl j M) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (h : 0 ≤ z.im) : pt (M z) ∈ closure (onSphere (nest j).outer.inside) := by
  rcases h.eq_or_lt with h1 | h1
  · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h1])
    have hx : |z.re| < 1 := (abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
    obtain ⟨h2, h3⟩ := D.flat hx
    rw [e, h3]
    exact N4_1.realPt_mem_closure (nest_valid j).2.2.1 ⟨h2.1.le, h2.2.le⟩
  · exact subset_closure (mid_out j ⟨_, D.mid hz h1, rfl⟩)

/-- **The inner window in the disk.** -/
theorem Dbl.inner (D : Dbl j M) : ∃ r ∈ Ioo (0:ℝ) 1, closure (onSphere (nest j).inner.inside) ⊆ (fun u => pt (M u)) '' hd r := by
  set K := hom j '' closedBall 0 (j.1.2.2.2.1 : ℝ) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).image (hom j).continuous
  have hsub : K ⊆ ⋃ n : ℕ, M '' ball 0 (1 - 1/((n:ℝ)+2)) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, e⟩ := (D.2 _).2 ⟨y, closedBall_subset_ball j.2.2.2.2.2.1 hy, rfl⟩
    have h1 : 0 < 1 - ‖z‖ := by linarith [mem_ball_zero_iff.1 hz]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
    refine mem_iUnion.2 ⟨n, z, ?_, e⟩
    rw [mem_ball_zero_iff]
    have : 1/((n:ℝ)+2) ≤ 1/((n:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hop : ∀ n : ℕ, IsOpen (M '' ball 0 (1 - 1/((n:ℝ)+2))) := fun n => by
    have h1 : ball (0:ℂ) (1 - 1/((n:ℝ)+2)) ⊆ ball 0 1 := ball_subset_ball (by
      have : 0 < 1/((n:ℝ)+2) := by positivity
      linarith)
    exact QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball (D.1.diff.mono h1) (D.1.inj.mono h1)
  have hmono : Monotone fun n : ℕ => M '' ball 0 (1 - 1/((n:ℝ)+2)) := fun a b hab => by
    refine image_mono (ball_subset_ball ?_)
    have : 1/((b:ℝ)+2) ≤ 1/((a:ℝ)+2) := one_div_le_one_div_of_le (by positivity) (by
      have : (a:ℝ) ≤ b := by exact_mod_cast hab
      linarith)
    linarith
  obtain ⟨n, hn⟩ := hKc.elim_directed_cover _ hop hsub hmono.directed_le
  have hp : 0 < 1/((n:ℝ)+2) := by positivity
  have hp1 : 1/((n:ℝ)+2) < 1 := by
    rw [div_lt_one (by positivity)]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  refine ⟨1 - 1/((n:ℝ)+2), ⟨by linarith, by linarith⟩, ?_⟩
  have h2 : closure (onSphere (nest j).inner.inside) ⊆ pt '' (K ∩ {z | 0 ≤ z.im}) := by
    refine closure_minimal ?_ ?_
    · rw [sph_inn]
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨_, ⟨⟨y, ball_subset_closedBall hy.2, rfl⟩, ?_⟩, rfl⟩
      show 0 ≤ (hom j y).im
      rw [flareHomeo_im]; exact (mul_pos j.2.2.1 hy.1).le
    · exact ((hKc.inter_right (isClosed_le continuous_const continuous_im)).image OnePoint.continuous_coe).isClosed
  rintro p hp3
  obtain ⟨w, ⟨hw, hw0⟩, rfl⟩ := h2 hp3
  obtain ⟨z, hz, rfl⟩ := hn hw
  have hz1 : z ∈ ball (0:ℂ) 1 := ball_subset_ball (by linarith) hz
  exact ⟨z, ⟨D.im_nonneg hz1 hw0, (mem_ball_zero_iff.1 hz).le⟩, rfl⟩

/-! ### A launch on the nest -/

theorem embed_pt (D : Dbl j M) {A : Launch} (hA : A.valid (nest j)) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (h : 0 ≤ z.im) :
    A.embed (pt (M z)) = pt (localCoord A.embed (M z)) := N4_1.embed_eq_pt_value hA (D.cl hz h)

/-- **The embedding of a launch extends to a symmetric chart.** -/
theorem ext_sym (D : Dbl j M) {A : Launch} (hA : A.valid (nest j)) : ∃ F, N5_2Fin.Sym 1 F ∧
    ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → A.embed (pt (M z)) = pt (F z) := by
  obtain ⟨-, a0, a1, a2, a3, a4, a5, -, -, a8⟩ := id hA
  set f : ℂ → ℂ := fun z => localCoord A.embed (M z) with hf
  have hMc : ContinuousOn M (ball 0 1) := D.1.diff.continuousOn
  have hup : ∀ z ∈ ball (0:ℂ) 1, 0 < z.im → 0 < (f z).im := fun z hz h => by
    obtain ⟨w, hw, e⟩ := a3 (mid_out j ⟨_, D.mid hz h, rfl⟩)
    have h1 := embed_pt D hA hz h.le
    rw [← e] at h1
    exact (OnePoint.coe_injective h1 : w = f z) ▸ hw
  have hre : ∀ z ∈ ball (0:ℂ) 1, z.im = 0 → (f z).im = 0 := fun z hz h => by
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h])
    have hx : |z.re| < 1 := (abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
    obtain ⟨h2, h3⟩ := D.flat hx
    rw [e]
    show (value (A.embed (pt (M ((z.re : ℝ) : ℂ))))).im = 0
    rw [h3, show A.embed (pt (((M ((z.re:ℝ):ℂ)).re : ℝ) : ℂ)) = realPt _ from a8 _ ⟨h2.1.le, h2.2.le⟩]
    exact ofReal_im _
  have hc : ContinuousOn f (ball 0 1 ∩ {z | 0 ≤ z.im}) := by
    have h1 : ContinuousOn (fun z => pt (M z)) (ball 0 1 ∩ {z | 0 ≤ z.im}) :=
      OnePoint.continuous_coe.comp_continuousOn (hMc.mono inter_subset_left)
    have h2 : ContinuousOn (fun z => A.embed (pt (M z))) (ball 0 1 ∩ {z | 0 ≤ z.im}) := a1.comp h1 fun y hy => D.cl hy.1 hy.2
    have h3 : ContinuousOn value {pole}ᶜ := fun x hx => (N4_5.continuousAt_value hx).continuousWithinAt
    refine h3.comp h2 fun y hy => ?_
    show A.embed (pt (M y)) ≠ pole
    rw [embed_pt D hA hy.1 hy.2]; exact OnePoint.coe_ne_infty _
  have hd : DifferentiableOn ℂ f (ball 0 1 ∩ {z | 0 < z.im}) := fun z hz =>
    ((a5.differentiableAt ((nest j).outer.inside.isOpen.mem_nhds (pt_mem (mid_out j ⟨_, D.mid hz.1 hz.2, rfl⟩)))).comp z
      (D.1.diff.differentiableAt (isOpen_ball.mem_nhds hz.1))).differentiableWithinAt
  have hi : InjOn f (ball 0 1 ∩ {z | 0 ≤ z.im}) := fun x hx y hy e => by
    refine D.1.inj hx.1 hy.1 (OnePoint.coe_injective (a2 (D.cl hx.1 hx.2) (D.cl hy.1 hy.2) ?_))
    show A.embed (pt (M x)) = A.embed (pt (M y))
    rw [embed_pt D hA hx.1 hx.2, embed_pt D hA hy.1 hy.2]; exact congrArg pt e
  obtain ⟨F, g1, g2, g3⟩ := N4_1.reflection_conj f 0 1 one_pos (by simpa using hc) (by simpa using hd) (by simpa using hre)
  have h0 : ((0:ℝ):ℂ) = 0 := ofReal_zero
  rw [h0] at g1 g2 g3
  have g4 : InjOn F (ball (0:ℂ) 1) := by
    have := N4_1.injOn_reflection (f := f) (g := F) (x := 0) (δ := 1) (by simpa using hup) (by simpa using hre) (by simpa using hi)
      (by simpa using g2) (by simpa using g3)
    simpa using this
  refine ⟨F, ⟨one_pos, g1, g4, fun x hx => ?_, fun z hz h => ?_, ?_⟩, fun z hz h => ?_⟩
  · have h1 := N5_2Fin.Sym.mem_ball_real.2 hx
    rw [g2 _ h1 (by simp)]; exact hre _ h1 (by simp)
  · rw [g2 z hz h.le]; exact hup z hz h
  · rw [g2 0 (mem_ball_self one_pos) (by simp)]
    show value (A.embed (pt (M 0))) = 0
    rw [D.1.zero, a0]; rfl
  · rw [g2 z hz h]; exact embed_pt D hA hz h

theorem halfDisk_ne : (𝓝[halfDisk 1] (0:ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
  have hd : 0 < min ε 1 / 2 := by positivity
  refine ⟨((min ε 1 / 2 : ℝ):ℂ)*I, ⟨by show 0 < (((min ε 1 / 2 : ℝ):ℂ)*I).im; simpa using hd, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hd]
    linarith [min_le_right ε 1]
  · rw [dist_zero_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hd]
    linarith [min_le_left ε 1]

theorem halfDisk_conn : IsPreconnected (halfDisk 1) := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected

theorem argOf_sub {x a : ℝ} {z : ℂ} (h : ArgOf x z) (ha : ArgOf a 1) : ArgOf (x - a) z := by
  refine ⟨h.1, h.2.trans ?_⟩
  have h1 : cis a = 1 := by
    have := ha.2; rw [norm_one, ofReal_one, one_mul] at this; exact this.symm
  have h2 : cis x = cis (x - a) * cis a := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h2, h1, mul_one]

/-- **The local field of a launch, read in the disk.** -/
theorem ext_field (D : Dbl j M) {A : Launch} (hA : A.valid (nest j)) {F θF θM : ℂ → ℂ} (SF : Sym F θF) (SM : Sym M θM)
    (hF : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → A.embed (pt (M z)) = pt (F z)) {a : ℝ} (ha : ArgOf a 1)
    (hl : Tendsto A.arg (𝓝[points (nest j).outer.inside] (0:ℂ)) (𝓝 a)) (k : ℝ) (f : HField) :
    coordField (hCap 1) F (fun u => (θF u).im) (chi k) f =
      coordField (hCap 1) M (fun u => (θM u).im - a) (chi k) (A.localField (nest j) k f) := by
  obtain ⟨-, a0, a1, a2, a3, a4, a5, a6, -, a8⟩ := id hA
  have hcap : points (hCap 1) = halfDisk 1 := N6_3Arg.points_hCap 1
  have hmo : ∀ z ∈ halfDisk 1, M z ∈ points (nest j).middle.inside := fun z hz => D.mid hz.2 hz.1
  have hoo : points (nest j).middle.inside ⊆ points (nest j).outer.inside := fun z hz => pt_mem (mid_out j ⟨z, hz, rfl⟩)
  have hcomp : EqOn (localCoord A.embed ∘ M) F (halfDisk 1) := fun z hz => by
    show value (A.embed (pt (M z))) = _
    rw [hF z hz.2 hz.1.le]; rfl
  have himp : ∀ z ∈ points (nest j).outer.inside, localCoord A.embed z ∈ points hWin := fun z hz => by
    obtain ⟨w, hw, e⟩ := a3 ⟨z, hz, rfl⟩
    show value (A.embed (pt z)) ∈ _
    rw [← e]; exact hw
  have hinj : InjOn (localCoord A.embed) (points (nest j).outer.inside) := fun x hx y hy e => by
    refine OnePoint.coe_injective (a2 (subset_closure ⟨x, hx, rfl⟩) (subset_closure ⟨y, hy, rfl⟩) ?_)
    show A.embed (pt x) = A.embed (pt y)
    rw [N4_1.embed_eq_pt_value hA (subset_closure ⟨x, hx, rfl⟩), N4_1.embed_eq_pt_value hA (subset_closure ⟨y, hy, rfl⟩)]
    exact congrArg pt e
  have L1 : Lift (halfDisk 1) (localCoord A.embed ∘ M) (fun z => A.arg (M z) + (θM z).im) :=
    N14_1.lift_comp_on (hcap ▸ (hCap 1).isOpen) (nest j).middle.inside.isOpen (a5.mono hoo) (D.1.diff.mono inter_subset_right) hmo
      ⟨a6.1.mono hoo, fun z hz => a6.2 z (hoo hz)⟩ SM.lift
  have L2 : Lift (halfDisk 1) F (fun z => A.arg (M z) + (θM z).im - a) := by
    refine ⟨L1.1.sub continuousOn_const, fun z hz => ?_⟩
    have e : deriv F z = deriv (localCoord A.embed ∘ M) z :=
      (Filter.eventuallyEq_of_mem ((hcap ▸ (hCap 1).isOpen : IsOpen (halfDisk 1)).mem_nhds hz) hcomp).deriv_eq.symm
    rw [e]; exact argOf_sub (L1.2 z hz) ha
  have hnb := halfDisk_ne
  have h0b : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have h01 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := ⟨by norm_num, one_pos⟩
  have im0 : ∀ {L τ : ℂ → ℂ}, Sym L τ → Tendsto (fun z => (τ z).im) (𝓝[halfDisk 1] 0) (𝓝 0) := fun {L τ} S => by
    have h1 : ContinuousAt τ 0 := (S.thol.differentiableAt (isOpen_ball.mem_nhds h0b)).continuousAt
    have h2 : (τ 0).im = 0 := by simpa using S.realT h01
    have h3 := (continuous_im.continuousAt.comp h1).tendsto.mono_left (nhdsWithin_le_nhds (s := halfDisk 1))
    have e : (im ∘ τ) 0 = 0 := h2
    rw [e] at h3; exact h3
  have hMt : Tendsto M (𝓝[halfDisk 1] 0) (𝓝[points (nest j).outer.inside] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using hoo (hmo z hz)⟩
    have := (D.1.diff.differentiableAt (isOpen_ball.mem_nhds h0b)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := halfDisk 1))
    rwa [D.1.zero] at this
  have E := N14_1.lift_eq_of_common_limit halfDisk_conn L2 SF.lift (x := 0) (l := 0)
    (by simpa using ((hl.comp hMt).add (im0 SM)).sub_const a) (im0 SF)
  symm
  refine N14_1.coordField_comp_on (chi k) (a5.mono hoo) (hinj.mono hoo) (fun z hz => himp z (hoo hz)) (a6.1.mono hoo) ?_ ?_ ?_ ?_ ?_ ?_ f
  all_goals rw [hcap]
  · exact D.1.diff.mono inter_subset_right
  · exact D.1.inj.mono inter_subset_right
  · exact hmo
  · exact SM.lift.1.sub continuousOn_const
  · exact hcomp
  · intro z hz
    have := E hz
    show A.arg (M z) + ((θM z).im - a) = _
    rw [← this]; ring

end IGBlueprint.Lib.N63_3Fin
