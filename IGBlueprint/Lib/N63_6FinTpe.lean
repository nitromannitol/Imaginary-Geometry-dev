import IGBlueprint.Lib.N63_6FinTpd
import IGBlueprint.Lib.N63_6FinWin
import IGBlueprint.Lib.N62_7FinWnd

/-!
# Node 63.6: the chart of a landed curve seen from one corner

`sg s`: the reflection of the plane for the left side. `fs A s P`: the hydrodynamic chart of the curve `A`, seen from the corner `P` on the
side `s` and turned to the right orientation. `slc_of`: for a `Slit` this is a chart in the sense of `Slc`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (Hc hf ext)
open IGBlueprint.Lib.N62_7Fin (Slit)

/-- The reflection for the left side, the identity for the right side. -/
def sg : Side → ℂ → ℂ
  | .left => fun v => -conj v
  | .right => fun v => v

theorem toRight_pt (s : Side) (v : ℂ) : s.toRight (pt v) = pt (sg s v) := by
  cases s
  · exact N1_1.mirror_pt v
  · rfl

theorem sg_sg (s : Side) (v : ℂ) : sg s (sg s v) = v := by cases s <;> simp [sg]

theorem sg_im (s : Side) (v : ℂ) : (sg s v).im = v.im := by cases s <;> simp [sg]

theorem sg_real (s : Side) (y : ℝ) : sg s y = ((s.sign * y : ℝ) : ℂ) := by cases s <;> simp [sg, Side.sign]

theorem sg_re (s : Side) (v : ℂ) : (sg s v).re = s.sign * v.re := by cases s <;> simp [sg, Side.sign]

theorem sg_cont (s : Side) : Continuous (sg s) := by cases s <;> unfold sg <;> fun_prop

theorem sg_norm (s : Side) (a b : ℂ) : ‖sg s a - sg s b‖ = ‖a - b‖ := by
  cases s
  · show ‖-conj a - -conj b‖ = _
    rw [show -conj a - -conj b = -conj (a - b) by rw [map_sub]; ring, norm_neg, norm_conj]
  · rfl

theorem sg_inj (s : Side) : Function.Injective (sg s) := (show Function.Involutive (sg s) from sg_sg s).injective

theorem sg_img (s : Side) (B : Set ℂ) : sg s '' B = sg s ⁻¹' B := congrFun (image_eq_preimage_of_inverse (sg_sg s) (sg_sg s)) B

theorem sgn_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

/-- The chart seen from the corner `P`. -/
def fs (A : Curve) (s : Side) (P : ℝ) (v : ℂ) : ℂ := sg s (hf A (P + sg s v))

/-- Conjugation by the reflection keeps holomorphic functions. -/
theorem sg_diff (s : Side) {F : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hF : DifferentiableOn ℂ F V) :
    DifferentiableOn ℂ (fun v => sg s (F (sg s v))) (sg s ⁻¹' V) := by
  cases s
  · intro v hv
    have h1 : DifferentiableAt ℂ F (-conj v) := hF.differentiableAt (hV.mem_nhds hv)
    have h2 : DifferentiableAt ℂ (fun u => F (-u)) (conj v) := by
      have : DifferentiableAt ℂ (fun u : ℂ => -u) (conj v) := differentiableAt_id.neg
      exact h1.comp (conj v) this
    have h3 := h2.conj_conj
    rw [conj_conj] at h3
    exact h3.neg.differentiableWithinAt
  · exact hF

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ}

theorem arg_mem_iff (s : Side) (P : ℝ) (v : ℂ) : ((P:ℂ) + sg s v).im = v.im := by simp [sg_im]

/-- The chart maps the closed half-plane to itself. -/
theorem hf_Hc (S : Slit A z x e p) {v : ℂ} (hv : v ∈ Hc) : hf A v ∈ Hc := by
  have h1 := S.mapsTo (N1_1.pt_mem_cl hv)
  rw [S.f_pt hv] at h1
  exact N6_3Fin.closure_half_coe h1

theorem width_pos' (S : Slit A z x e p) : 0 < e .right - e .left := by linarith [S.mid.1, S.mid.2]

theorem ends (s : Side) (a : ℝ) : (e s + s.sign * a = e .left ∨ e s + s.sign * a = e .right) ↔ a = 0 ∨ a = -(e .right - e .left) := by
  cases s
  · simp only [Side.sign]
    constructor
    · rintro (h | h)
      · left; linarith
      · right; linarith
    · rintro (h | h)
      · left; linarith
      · right; linarith
  · simp only [Side.sign]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith

theorem hf_real_val (S : Slit A z x e p) (v : ℝ) : A.hydroChart (realPt v) = pt (hf A v) := S.f_real v

theorem in_trace (S : Slit A z x e p) {v : ℝ} (h : hf A v ∉ A.finiteTrace) : v ∉ Icc (e .left) (e .right) := fun hv => h (by
  have := S.inner_mem hv; rwa [S.f_real] at this)

theorem level_fin (S : Slit A z x e p) (c : ℂ) : {v ∈ Hc | hf A v = c}.Finite := by
  have h1 : ({v | v ∈ H ∧ hf A v = c} : Set ℂ).Subsingleton := fun a ha b hb => S.bij.injOn ha.1 hb.1 (ha.2.trans hb.2.symm)
  have hinj : ∀ s : Side, ({v : ℝ | v ∈ uIoo p (e s) ∧ hf A v = c}).Subsingleton := fun s a ha b hb => by
    have h2 := S.inj s ⟨a, ha.1, rfl⟩ ⟨b, hb.1, rfl⟩ (by rw [S.f_real, S.f_real, ha.2, hb.2])
    exact N43_3Fin.realPt_injective h2
  have h3 : ({v : ℝ | v ∉ Icc (e .left) (e .right) ∧ hf A v = c}).Subsingleton := fun a ha b hb =>
    S.re_inj ha.1 hb.1 (by rw [ha.2, hb.2])
  have h4 : ({v : ℝ | hf A v = c}).Finite := by
    refine ((h3.finite.union ((hinj .left).finite.union (hinj .right).finite)).union (toFinite {p, e .left, e .right})).subset fun v hv => ?_
    by_cases h5 : v ∈ Icc (e .left) (e .right)
    · by_cases h6 : v ∈ ({p, e .left, e .right} : Set ℝ)
      · exact Or.inr h6
      · simp only [mem_insert_iff, mem_singleton_iff, not_or] at h6
        rcases lt_or_gt_of_ne h6.1 with h7 | h7
        · refine Or.inl (Or.inr (Or.inl ⟨?_, hv⟩))
          rw [uIoo_of_gt S.mid.1]; exact ⟨lt_of_le_of_ne h5.1 (Ne.symm h6.2.1), h7⟩
        · refine Or.inl (Or.inr (Or.inr ⟨?_, hv⟩))
          rw [uIoo_of_lt S.mid.2]; exact ⟨h7, lt_of_le_of_ne h5.2 h6.2.2⟩
    · exact Or.inl (Or.inl ⟨h5, hv⟩)
  refine (h1.finite.union (h4.image fun v : ℝ => (v:ℂ))).subset fun v hv => ?_
  rcases (show 0 ≤ v.im from hv.1).eq_or_lt with h5 | h5
  · have h6 := real_of h5.symm
    exact Or.inr ⟨v.re, by show hf A _ = c; rw [← h6]; exact hv.2, h6.symm⟩
  · exact Or.inl ⟨h5, hv.2⟩

/-- **The chart of a landed curve seen from a corner.** -/
theorem slc_of (S : Slit A z x e p) (s : Side) :
    Slc (fs A s (e s)) (sg s '' ext A) (sg s '' A.finiteTrace) (s.sign * x) (e .right - e .left) := by
  have hTc := N59_2Fin.isCompact_slit S.trace_sub
  have hmH : ∀ v, (e s:ℂ) + sg s v ∈ H ↔ v ∈ H := fun v => by
    show 0 < ((e s:ℂ) + sg s v).im ↔ 0 < v.im; rw [arg_mem_iff]
  have hmHc : ∀ v, (e s:ℂ) + sg s v ∈ Hc ↔ v ∈ Hc := fun v => by
    show 0 ≤ ((e s:ℂ) + sg s v).im ↔ 0 ≤ v.im; rw [arg_mem_iff]
  have hre : ∀ v : ℝ, (e s:ℂ) + sg s v = ((e s + s.sign * v : ℝ) : ℂ) := fun v => by rw [sg_real]; push_cast; ring
  have hso : ∀ y ∈ Hc, sg s y ∈ Hc := fun y hy => by show 0 ≤ (sg s y).im; rw [sg_im]; exact hy
  have hcc : Continuous fun v : ℂ => (e s:ℂ) + sg s v := continuous_const.add (sg_cont s)
  obtain ⟨o, hextc⟩ : ∃ o, ext A = connectedComponentIn (H \ A.finiteTrace) o := by
    obtain ⟨R, hR⟩ := hTc.isBounded.subset_ball (0:ℂ)
    have h1 := InteractingSLE.H_diff_fillH (A := A.finiteTrace) (R := max R 1) (by positivity)
      (by rw [hTc.isClosed.closure_eq]; exact hR.trans (ball_subset_ball (le_max_left _ _)))
    rw [hTc.isClosed.closure_eq] at h1
    exact ⟨_, h1⟩
  have hexto : IsOpen (ext A) := by
    have h1 := S.hy.hull.isOpen
    have h2 : QuantumZipper.H \ N29_4Fin.Kf A.halfCut 1 = ext A := N59_2Fin.ext_eq S.trace_sub
    rwa [h2] at h1
  have hxT : (x:ℂ) ∈ A.finiteTrace := by
    show pt x ∈ A.trace
    have h1 : A.finish ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [S.finish] at h1; exact h1
  have hneg : ∀ {w : ℝ}, w ≠ s.sign * x → s.sign * w ≠ x := fun {w} h h' => h (by rw [← h', ← mul_assoc, sgn_sq, one_mul])
  have hsw : ∀ w : ℝ, sg s ((s.sign * w : ℝ) : ℂ) = w := fun w => by rw [← sg_real, sg_sg]
  refine
    { hol := ?_, cont := ?_, sph := ?_, bij := ?_, im := fun v hv => hso _ (hf_Hc S ((hmHc v).2 hv)), rl := fun v h => ?_, bdd := ?_, uo := ?_,
      uc := ?_, sub := ?_, comp := fun C hC hCs hCn => ?_, tc := hTc.image (sg_cont s), ts := ?_, tr := ?_, tx := ⟨x, hxT, sg_real s x⟩, tn := ?_,
      rcl := fun w hw => ?_, surj := fun w hw => ?_, fib := fun c => ?_, rinj := fun v v' hn he => ?_, tip := fun v => ?_, pos := width_pos' S }
  · have h1 : DifferentiableOn ℂ (hf A) H := (N59_2Fin.conf_at S.hy).1
    have h2 : DifferentiableOn ℂ (fun v => hf A ((s.sign * (s.sign * e s) : ℝ) + v)) H := by
      rw [← mul_assoc, sgn_sq, one_mul]
      refine h1.comp (by fun_prop) fun v hv => ?_
      have hv' : 0 < v.im := hv
      show 0 < ((e s:ℂ) + v).im; simpa using hv'
    have h3 := sg_diff s QuantumZipper.isOpen_H h2
    rw [← mul_assoc, sgn_sq, one_mul] at h3
    exact h3.mono fun v hv => by show 0 < (sg s v).im; rw [sg_im]; exact hv
  · exact (sg_cont s).comp_continuousOn (S.cont.comp hcc.continuousOn fun v hv => (hmHc v).2 hv)
  · -- on the sphere
    have h1 : ContinuousOn (s.toRight ∘ A.hydroChart ∘ translate (e s) ∘ s.toRight) (closure half) := by
      refine (cont_toRight s).comp_continuousOn (S.contF.comp ((N5_2.continuous_translate _).comp (cont_toRight s)).continuousOn fun y hy => ?_)
      have h2 := toRight_cl s hy
      show translate (e s) (s.toRight y) ∈ closure half
      generalize s.toRight y = q at h2 ⊢
      induction q using OnePoint.rec with
      | infty => exact N17_2Chart.pole_mem
      | coe v =>
        have h3 : 0 ≤ v.im := N6_3Fin.closure_half_coe h2
        show pt (v + ((e s : ℝ) : ℂ)) ∈ _
        exact N1_1.pt_mem_cl (by simpa using h3)
    refine h1.congr fun y hy => ?_
    induction y using OnePoint.rec with
    | infty =>
      have e1 : s.toRight (OnePoint.infty : Sph) = pole := by cases s <;> rfl
      show pole = s.toRight (A.hydroChart (translate (e s) (s.toRight _)))
      rw [e1, show translate (e s) pole = pole from rfl, S.f_pole]; exact e1.symm
    | coe v =>
      have h3 : v ∈ Hc := N6_3Fin.closure_half_coe hy
      show pt (fs A s (e s) v) = s.toRight (A.hydroChart (translate (e s) (s.toRight (pt v))))
      rw [toRight_pt, show translate (e s) (pt (sg s v)) = pt ((e s:ℂ) + sg s v) from congrArg pt (add_comm _ _),
        S.f_pt ((hmHc v).2 h3), toRight_pt]; rfl
  · refine ⟨fun v hv => ⟨_, S.bij.mapsTo ((hmH v).2 hv), rfl⟩, fun v hv v' hv' h => ?_, ?_⟩
    · have h1 := S.bij.injOn ((hmH v).2 hv) ((hmH v').2 hv') (sg_inj s h)
      exact sg_inj s (add_left_cancel h1)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨v, hv, rfl⟩ := S.bij.surjOn hy
      refine ⟨sg s (v - e s), ?_, ?_⟩
      · have hv' : 0 < v.im := hv
        show 0 < (sg s (v - e s)).im; rw [sg_im]; simpa using hv'
      · show sg s (hf A (e s + sg s (sg s (v - e s)))) = _
        rw [sg_sg]; congr 2; ring
  · obtain ⟨y, hy, h1⟩ := h
    have h2 := sg_inj s h1
    rw [hre, ] at h2; rw [h2] at hy
    exact S.real_notMem _ hy
  · obtain ⟨M, hM⟩ := S.bdd
    refine ⟨M + |e s|, fun v hv => ?_⟩
    have h1 : fs A s (e s) v - v = sg s (hf A (e s + sg s v)) - sg s (sg s v) := by rw [sg_sg]; rfl
    rw [h1, sg_norm]
    calc _ = ‖(hf A (e s + sg s v) - (e s + sg s v)) + (e s:ℂ)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_real]; exact add_le_add (hM _ ((hmHc v).2 hv)) le_rfl)
  · rw [sg_img]; exact hexto.preimage (sg_cont s)
  · refine IsConnected.image ?_ _ (sg_cont s).continuousOn
    rw [← S.bij.image_eq]
    exact ⟨⟨_, I, by show 0 < I.im; simp, rfl⟩, H_conn.image _ (S.cont.mono N59_2Fin.H_sub)⟩
  · rintro _ ⟨y, hy, rfl⟩
    have h1 := S.ext_sub_H hy
    exact ⟨by show 0 < (sg s y).im; rw [sg_im]; exact h1.1, fun ⟨y', hy', h2⟩ => h1.2 (sg_inj s h2 ▸ hy')⟩
  · have h1 : IsPreconnected (sg s '' C) := hC.image _ (sg_cont s).continuousOn
    have h2 : sg s '' C ⊆ H \ A.finiteTrace := by
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨h3, h4⟩ := hCs hc
      exact ⟨by show 0 < (sg s c).im; rw [sg_im]; exact h3, fun h5 => h4 ⟨_, h5, sg_sg s c⟩⟩
    obtain ⟨c, hc, y, hy, h3⟩ := hCn
    have h4 : sg s c ∈ ext A := by rw [← h3, sg_sg]; exact hy
    have h5 : sg s '' C ⊆ ext A := by
      rw [hextc] at h4 ⊢
      rw [connectedComponentIn_eq h4]
      exact h1.subset_connectedComponentIn ⟨c, hc, rfl⟩ h2
    intro d hd
    exact ⟨sg s d, h5 ⟨d, hd, rfl⟩, sg_sg s d⟩
  · rintro _ ⟨y, hy, rfl⟩; exact hso y (N6_3Fin.closure_half_coe (S.trace_sub hy).1)
  · rintro _ ⟨y, hy, rfl⟩ h
    rw [sg_im] at h
    have h1 := S.trace_real hy h
    rw [h1, sg_real]
  · have h1 : z ∈ A.finiteTrace := by
      show pt z ∈ A.trace; rw [← S.start]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    exact ⟨sg s z, ⟨z, h1, rfl⟩, by show 0 < (sg s z).im; rw [sg_im]; exact S.seed⟩
  · have h1 := S.real_closure (hneg hw)
    have h2 := image_closure_subset_closure_image (sg_cont s) ⟨_, h1, rfl⟩
    rwa [hsw] at h2
  · obtain ⟨v, hv⟩ := S.surj_real (hneg hw)
    refine ⟨s.sign * (v - e s), ?_⟩
    show sg s (hf A (e s + sg s _)) = w
    rw [hre, ← mul_assoc, sgn_sq, one_mul, add_sub_cancel, hv, hsw]
  · refine ((level_fin S (sg s c)).preimage (f := fun v => (e s:ℂ) + sg s v) (fun a _ b _ h => sg_inj s (add_left_cancel h))).subset fun v hv => ?_
    exact ⟨(hmHc v).2 hv.1, by rw [← hv.2]; exact (sg_sg s _).symm⟩
  · have h1 : ∀ v : ℝ, fs A s (e s) v = sg s (hf A ((e s + s.sign * v : ℝ) : ℂ)) := fun v => by unfold fs; rw [hre]
    rw [h1] at hn
    rw [h1, h1] at he
    have h2 := sg_inj s he
    have h3 := in_trace S fun h => hn ⟨_, h, rfl⟩
    have h4 := in_trace S fun h => hn ⟨_, h2 ▸ h, rfl⟩
    have h5 := S.re_inj h3 h4 (by rw [h2])
    have h6 : s.sign * v = s.sign * v' := add_left_cancel h5
    have hs0 : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
    exact mul_left_cancel₀ hs0 h6
  · rw [← ends s v, ← S.corner, S.f_real]
    have h1 : fs A s (e s) v = sg s (hf A ((e s + s.sign * v : ℝ) : ℂ)) := by unfold fs; rw [hre]
    rw [h1]
    constructor
    · intro h
      have h2 := congrArg (sg s) h
      rw [sg_sg, hsw] at h2
      rw [h2]; rfl
    · intro h
      rw [show hf A ((e s + s.sign * v : ℝ) : ℂ) = x from OnePoint.coe_injective h, sg_real]

end IGBlueprint.Lib.N63_6Fin
