import IGBlueprint.Lib.N37_4FinHol
import IGBlueprint.Lib.N37_4FinGrpClk
import IGBlueprint.Lib.N2_3Phys

/-!
# Node 37.4: slit views from charts with clocks

`Acc U a d φ I τ σ`: the injective holomorphic map `φ` of the half plane into the face `d.C` is continuous up to the interval `I`; there it
follows the ray with the clocks `τ` (right) and `σ` (left), which run through all times between the opening and the closing.
`Acc.view`: such a map gives a slit view along the banks of the face. The banks are curves up to a change of clock.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin

variable {U : Window} {a : Ray} {d : SlitFace}

/-- The point of the opening. -/
def startAt (U : Window) (a : Ray) (o : Option ℝ) : ℂ := match o with
  | none => 0
  | some u => posAt U a u

/-- **One bank.** A curve which follows the ray with a strictly increasing clock is the part of the ray between the times. -/
theorem side_curve (r : Rays U a) {o : Option ℝ} {x : ℝ} (hx : 0 < x) {g : ℝ → ℂ} {τ : ℝ → ℝ} (hs : τ x ∈ Alive U a)
    (hm : StrictMonoOn τ (Ioc 0 x)) (hv : ∀ y ∈ Ioc 0 x, g y = posAt U a (τ y)) (h0 : g 0 = startAt U a o)
    (hlo : ∀ u, o = some u → ∀ y ∈ Ioc 0 x, u < τ y)
    (hsur : ∀ s ≤ τ x, (∀ u, o = some u → u < s) → ∃ y ∈ Ioc 0 x, τ y = s) :
    Curve.ofFun (fun t => pt (g (t * x))) = Ray.betweenCuts U a o (τ x) := by
  have hxI : x ∈ Ioc 0 x := ⟨hx, le_rfl⟩
  have hgen : ∀ t ∈ Ioc (0 : ℝ) 1, t * x ∈ Ioc 0 x := fun t ht => ⟨mul_pos ht.1 hx, by nlinarith [ht.2]⟩
  have hmono : ∀ y ∈ Ioc 0 x, τ y ≤ τ x := fun y hy => hm.monotoneOn hy hxI hy.2
  rcases o with _ | u
  · -- from the seed
    rw [cut_none r.fine hs (head_cont r.fine hs)]
    have hGv : ∀ t ∈ Ioc (0 : ℝ) 1, headF U a (τ x) t = pt (posAt U a (τ x + Real.log t)) := fun t ht => ite_eq_right (not_le.2 ht.1)
    set φ : ℝ → ℝ := fun t => if t ≤ 0 then 0 else Real.exp (τ (t * x) - τ x) with hφ
    have hφv : ∀ t ∈ Ioc (0 : ℝ) 1, φ t = Real.exp (τ (t * x) - τ x) := fun t ht => by simp only [hφ, not_le.2 ht.1, ite_false]
    have hφm : ∀ t ∈ Ioc (0 : ℝ) 1, φ t ∈ Ioc (0 : ℝ) 1 := fun t ht => by
      rw [hφv t ht]
      exact ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith [hmono _ (hgen t ht)])⟩
    have hφ0 : φ 0 = 0 := by simp [hφ]
    have hck : Clk φ := by
      refine ⟨fun s hs' t ht hst => ?_, fun t ht => ?_, fun v hv' => ?_⟩
      · rcases hs'.1.eq_or_lt with h | h
        · rw [← h, hφ0]
          rcases ht.1.eq_or_lt with h' | h'
          · rw [← h', hφ0]
          · exact (hφm t ⟨h', ht.2⟩).1.le
        · rw [hφv s ⟨h, hs'.2⟩, hφv t ⟨h.trans_le hst, ht.2⟩]
          refine Real.exp_le_exp.2 (sub_le_sub_right ?_ _)
          exact hm.monotoneOn (hgen s ⟨h, hs'.2⟩) (hgen t ⟨h.trans_le hst, ht.2⟩) (by nlinarith)
      · rcases ht.1.eq_or_lt with h | h
        · rw [← h, hφ0]; exact ⟨le_rfl, zero_le_one⟩
        · exact Ioc_subset_Icc_self (hφm t ⟨h, ht.2⟩)
      · rcases hv'.1.eq_or_lt with h | h
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hφ0, h]⟩
        · obtain ⟨y, hy, he⟩ := hsur (τ x + Real.log v) (by linarith [Real.log_nonpos h.le hv'.2]) (fun u hu => by simp at hu)
          have h1 : y / x ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hy.1 hx, (div_le_one hx).2 hy.2⟩
          refine ⟨y / x, Ioc_subset_Icc_self h1, ?_⟩
          rw [hφv _ h1, div_mul_cancel₀ _ hx.ne', he, add_sub_cancel_left, Real.exp_log h]
    refine ofFun_reparam (g := headF U a (τ x)) (head_cont r.fine hs) hck fun t ht => ?_
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hφ0, zero_mul, h0]; exact ite_eq_left le_rfl
    · rw [hGv _ (hφm t ⟨h, ht.2⟩), hφv t ⟨h, ht.2⟩, Real.log_exp, add_sub_cancel, hv _ (hgen t ⟨h, ht.2⟩)]
  · -- from an opening
    have hux : u < τ x := hlo u rfl x hxI
    have hl : 0 < τ x - u := sub_pos.2 hux
    rw [cut_some r.fine hs hux.le]
    set φ : ℝ → ℝ := fun t => if t ≤ 0 then 0 else (τ (t * x) - u) / (τ x - u) with hφ
    have hφv : ∀ t ∈ Ioc (0 : ℝ) 1, φ t = (τ (t * x) - u) / (τ x - u) := fun t ht => by simp only [hφ, not_le.2 ht.1, ite_false]
    have hφm : ∀ t ∈ Ioc (0 : ℝ) 1, φ t ∈ Ioc (0 : ℝ) 1 := fun t ht => by
      rw [hφv t ht]
      exact ⟨div_pos (sub_pos.2 (hlo u rfl _ (hgen t ht))) hl, (div_le_one hl).2 (by linarith [hmono _ (hgen t ht)])⟩
    have hφ0 : φ 0 = 0 := by simp [hφ]
    have hle : ∀ v ∈ Icc (0 : ℝ) 1, u + (τ x - u) * v ≤ τ x := fun v hv' => by nlinarith [hv'.2]
    have hck : Clk φ := by
      refine ⟨fun s hs' t ht hst => ?_, fun t ht => ?_, fun v hv' => ?_⟩
      · rcases hs'.1.eq_or_lt with h | h
        · rw [← h, hφ0]
          rcases ht.1.eq_or_lt with h' | h'
          · rw [← h', hφ0]
          · exact (hφm t ⟨h', ht.2⟩).1.le
        · rw [hφv s ⟨h, hs'.2⟩, hφv t ⟨h.trans_le hst, ht.2⟩]
          refine (div_le_div_iff_of_pos_right hl).2 (sub_le_sub_right ?_ _)
          exact hm.monotoneOn (hgen s ⟨h, hs'.2⟩) (hgen t ⟨h.trans_le hst, ht.2⟩) (by nlinarith)
      · rcases ht.1.eq_or_lt with h | h
        · rw [← h, hφ0]; exact ⟨le_rfl, zero_le_one⟩
        · exact Ioc_subset_Icc_self (hφm t ⟨h, ht.2⟩)
      · rcases hv'.1.eq_or_lt with h | h
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hφ0, h]⟩
        · obtain ⟨y, hy, he⟩ := hsur (u + (τ x - u) * v) (hle v hv') (fun u' hu => by
            obtain rfl := Option.some.inj hu; linarith [mul_pos hl h])
          have h1 : y / x ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hy.1 hx, (div_le_one hx).2 hy.2⟩
          refine ⟨y / x, Ioc_subset_Icc_self h1, ?_⟩
          rw [hφv _ h1, div_mul_cancel₀ _ hx.ne', he, add_sub_cancel_left, mul_div_cancel_left₀ _ hl.ne']
    refine ofFun_reparam (g := midF U a u (τ x)) (mid_cont r.fine hs hux.le) hck fun t ht => ?_
    show pt (posAt U a (u + (τ x - u) * φ t)) = _
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hφ0, zero_mul, h0, mul_zero, add_zero]; rfl
    · rw [hφv t ⟨h, ht.2⟩, mul_div_cancel₀ _ hl.ne', add_sub_cancel, hv _ (hgen t ⟨h, ht.2⟩)]

/-! ### From a chart with clocks to a slit view -/

theorem open_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

/-- A chart of the face with clocks along both banks. -/
structure Acc (U : Window) (a : Ray) (d : SlitFace) (φ : ℂ → ℂ) (I : Set ℝ) (τ σ : ℝ → ℝ) : Prop where
  op : IsOpen I
  oc : OrdConnected I
  z0 : 0 ∈ I
  diff : DifferentiableOn ℂ φ H
  inj : InjOn φ H
  maps : MapsTo φ H (points d.C)
  cont : ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' I)
  open0 : φ 0 = startAt U a (d.opens.map (SlitFace.time .right))
  rv : ∀ x ∈ I, 0 < x → τ x ∈ Alive U a ∧ d.between .right (τ x) ∧ φ x = posAt U a (τ x)
  rm : StrictMonoOn τ (I ∩ Ioi 0)
  rs : ∀ s ∈ Alive U a, d.between .right s → ∃ x ∈ I, 0 < x ∧ τ x = s
  lv : ∀ x ∈ I, x < 0 → σ x ∈ Alive U a ∧ d.between .left (σ x) ∧ φ x = posAt U a (σ x)
  lm : StrictAntiOn σ (I ∩ Iio 0)
  ls : ∀ s ∈ Alive U a, d.between .left s → ∃ x ∈ I, x < 0 ∧ σ x = s

namespace Acc
variable {φ : ℂ → ℂ} {I : Set ℝ} {τ σ : ℝ → ℝ} {p : Seed}

/-- Both times of an opening have the same point. -/
theorem start_eq (r : Rays U a) (hd : d.valid p U a) : startAt U a (d.opens.map (SlitFace.time .right)) = startAt U a (d.opens.map (SlitFace.time .left)) := by
  rcases ho : d.opens with _ | u
  · rfl
  · obtain ⟨h1, h2, h3⟩ := hd.2.1 u ho
    show posAt U a u.1 = posAt U a u.2
    rw [← r.fine.walks.exp_logPath h1 (r.fine.ne_zero h1), ← r.fine.walks.exp_logPath h2 (r.fine.ne_zero h2), h3]
    exact N29_5Fin.exp_deck 1 _

theorem start_range (r : Rays U a) (hd : d.valid p U a) : startAt U a (d.opens.map (SlitFace.time .right)) ∈ Ray.rangeAt U 0 a := by
  rcases ho : d.opens with _ | u
  · exact r.range_iff.2 (Or.inl rfl)
  · exact r.range_iff.2 (Or.inr ⟨u.1, (hd.2.1 u ho).1, rfl⟩)

/-- One bank of the view, for both sides. -/
theorem bank_side (r : Rays U a) (e : Side) {g : ℝ → ℂ} {J : Set ℝ} {κ : ℝ → ℝ} (hJ : OrdConnected J) (hJ0 : 0 ∈ J)
    (h0 : g 0 = startAt U a (d.opens.map (SlitFace.time e)))
    (hv : ∀ x ∈ J, 0 < x → κ x ∈ Alive U a ∧ d.between e (κ x) ∧ g x = posAt U a (κ x)) (hm : StrictMonoOn κ (J ∩ Ioi 0))
    (hs : ∀ s ∈ Alive U a, d.between e s → ∃ x ∈ J, 0 < x ∧ κ x = s) :
    (fun x => Curve.ofFun fun t => pt (g (t * x))) '' (J ∩ Ioi 0) = d.arm U a e := by
  have key : ∀ x ∈ J ∩ Ioi 0, Curve.ofFun (fun t => pt (g (t * x))) = Ray.betweenCuts U a (d.opens.map (SlitFace.time e)) (κ x) := by
    rintro x ⟨hxJ, hx⟩
    have hsub : Ioc 0 x ⊆ J ∩ Ioi 0 := fun y hy => ⟨hJ.out hJ0 hxJ ⟨hy.1.le, hy.2⟩, hy.1⟩
    obtain ⟨h1, h2, -⟩ := hv x hxJ hx
    refine side_curve r hx h1 (hm.mono hsub) (fun y hy => (hv y (hsub hy).1 hy.1).2.2) h0 (fun u hu y hy => ?_) fun s hsx hlo => ?_
    · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 hu
      exact (hv y (hsub hy).1 hy.1).2.1.1 u' hu'
    · obtain ⟨y, hy, hy0, he⟩ := hs s (N28_2Fin.low_alive h1 hsx) ⟨fun u hu => hlo _ (by rw [hu]; rfl),
        fun v hv' => hsx.trans_lt (h2.2 v hv')⟩
      exact ⟨y, ⟨hy0, (hm.le_iff_le ⟨hy, hy0⟩ ⟨hxJ, hx⟩).1 (he.trans_le hsx)⟩, he⟩
  ext c
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, -⟩ := hv x hx.1 hx.2
    exact ⟨κ x, h1, h2, key x hx⟩
  · rintro ⟨s, h1, h2, rfl⟩
    obtain ⟨x, hx, hx0, rfl⟩ := hs s h1 h2
    exact ⟨x, ⟨hx, hx0⟩, key x ⟨hx, hx0⟩⟩

/-- **A chart with clocks gives a slit view along the banks.** -/
theorem view (r : Rays U a) (hd : d.valid p U a) (A : Acc U a d φ I τ σ) : ∃ v : SlitView, v.followsBanks d U a := by
  have hWo : IsOpen (φ '' H) := QuantumZipper.CA.isOpen_image_of_injOn open_H A.diff A.inj open_H subset_rfl
  have hsub : φ '' H ⊆ points d.C := A.maps.image_subset
  set f : SphereMap := fun q => q.elim pole fun z => pt (φ z) with hf
  have hfp : ∀ z : ℂ, f (pt z) = pt (φ z) := fun z => rfl
  have hCo : ∀ x ∈ I, φ x ∈ Ray.rangeAt U 0 a := fun x hx => by
    rcases lt_trichotomy x 0 with h | h | h
    · obtain ⟨h1, -, h2⟩ := A.lv x hx h
      exact r.range_iff.2 (Or.inr ⟨_, h1, h2⟩)
    · rw [h, Complex.ofReal_zero, A.open0]; exact start_range r hd
    · obtain ⟨h1, -, h2⟩ := A.rv x hx h
      exact r.range_iff.2 (Or.inr ⟨_, h1, h2⟩)
  have hCd : ∀ w ∈ points d.C, w ∉ Ray.rangeAt U 0 a := by
    obtain ⟨z, hz, h⟩ := hd.1
    intro w hw; rw [h] at hw; exact (connectedComponentIn_subset _ _ hw).2
  have hfc : ContinuousOn f (half ∪ realPt '' I) := by
    have h1 : half ∪ realPt '' I = pt '' (H ∪ (fun x : ℝ => (x : ℂ)) '' I) := by
      rw [image_union, image_image]; rfl
    rw [h1]
    exact (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2 (OnePoint.continuous_coe.comp_continuousOn A.cont)
  refine ⟨⟨⟨φ '' H, hWo⟩, I, f⟩, ⟨fun z hz => hsub hz, A.op, A.oc, A.z0, ⟨N1_2.isRegion_half, ?_, ?_, ?_, ?_⟩, hfc, ?_⟩, fun e => ?_⟩
  · exact N2_3.isRegion_pt_image ⟨hWo, ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩).image _ A.diff.continuousOn⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨φ z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
      exact congrArg pt (A.inj hz hw (OnePoint.coe_injective h))
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
  · exact hfc.mono subset_union_left
  · rintro z ⟨w, hw, he⟩ -
    obtain rfl := OnePoint.coe_injective he
    exact (A.diff w hw).differentiableAt (open_H.mem_nhds hw)
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : IsOpen (onSphere d.C) := OnePoint.isOpenEmbedding_coe.isOpenMap _ d.C.isOpen
    rw [h1.frontier_eq]
    refine ⟨?_, ?_⟩
    · have h2 : ((x : ℝ) : ℂ) ∈ closure H := N29_7Fin.ofReal_clH x
      have h3 : ContinuousWithinAt f half (realPt x) := (hfc _ (Or.inr ⟨x, hx, rfl⟩)).mono subset_union_left
      refine closure_mono ?_ (h3.mem_closure_image (image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h2)))
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨φ z, hsub ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨w, hw, he⟩
      have h2 : w = φ x := OnePoint.coe_injective he
      exact hCd w hw (h2 ▸ hCo x hx)
  · cases e
    · rw [← bank_side r .left (g := fun x => φ ((-x : ℝ) : ℂ)) (J := (fun x => -x) ⁻¹' I) (κ := fun x => σ (-x)) ?_ (by simpa using A.z0)
        (by simp only [neg_zero, Complex.ofReal_zero]; rw [A.open0, start_eq r hd]) (fun x hx h => A.lv (-x) hx (by linarith))
        (fun x hx y hy h => A.lm ⟨hy.1, by simpa using hy.2⟩ ⟨hx.1, by simpa using hx.2⟩ (by linarith)) fun s h1 h2 => ?_]
      · ext c
        constructor
        · rintro ⟨x, ⟨hx, hxI⟩, rfl⟩
          refine ⟨-x, ⟨by simpa using hxI, by simpa using N29_7Fin.mem_ray.2.1 hx⟩, ?_⟩
          show Curve.ofFun _ = Curve.ofFun _
          congr 1; funext t; show pt (φ ((-(t * -x) : ℝ) : ℂ)) = pt (φ ((t * x : ℝ) : ℂ)); congr 3; ring
        · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
          refine ⟨-x, ⟨N29_7Fin.mem_ray.2.2 (by simpa using hx0), hx⟩, ?_⟩
          show Curve.ofFun _ = Curve.ofFun _
          congr 1; funext t; show pt (φ ((t * -x : ℝ) : ℂ)) = pt (φ ((-(t * x) : ℝ) : ℂ)); congr 3; ring
      · exact ⟨fun x hx y hy z hz => A.oc.out hy hx ⟨by linarith [hz.2], by linarith [hz.1]⟩⟩
      · obtain ⟨x, hx, hx0, he⟩ := A.ls s h1 h2
        exact ⟨-x, by simpa using hx, by linarith, by simpa using he⟩
    · rw [← bank_side r .right (g := fun x => φ (x : ℂ)) A.oc A.z0 (by rw [Complex.ofReal_zero]; exact A.open0) A.rv A.rm A.rs]
      ext c
      constructor
      · rintro ⟨x, ⟨hx, hxI⟩, rfl⟩; exact ⟨x, ⟨hxI, N29_7Fin.mem_ray.1.1 hx⟩, rfl⟩
      · rintro ⟨x, ⟨hxI, hx⟩, rfl⟩; exact ⟨x, ⟨N29_7Fin.mem_ray.1.2 hx, hxI⟩, rfl⟩

end Acc
end IGBlueprint.Lib.N37_4Fin
