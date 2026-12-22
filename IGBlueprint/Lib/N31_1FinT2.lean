import IGBlueprint.Lib.N31_1FinDefs
import IGBlueprint.Lib.N27_5CnlJoint

/-!
# Node 31.1, piece T2: the joining events

`joinedLaw`: for a closed set `S` the event `Joined (ln F θ z h) (ln F θ w h) S` is null measurable, because the pairs
of paths with this property are a projection of a closed set (`analytic_joined`); and the chance that no ray of a list
is joined to a given ray in a disc is invariant under translations and dilations.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N27_5Cnl (pathOf pathOf_eq measurable_pathOf polish_cc polish_cr null_preimage)

/-! ### Joined paths under maps and changes of time -/

variable {x y : ℝ → ℂ} {S S' : Set ℂ}

theorem joined_map {f : ℂ → ℂ} (hf : Function.Injective f) (hS : ∀ u, f u ∈ S' ↔ u ∈ S) :
    Joined (f ∘ x) (f ∘ y) S' ↔ Joined x y S :=
  ⟨fun ⟨s, t, ⟨e, he⟩, h1, h2⟩ => ⟨s, t, ⟨e, fun r => hf (he r)⟩, fun r hr => (hS _).1 (h1 r hr),
    fun r hr => (hS _).1 (h2 r hr)⟩,
  fun ⟨s, t, h, h1, h2⟩ => ⟨s, t, h.map f, fun r hr => (hS _).2 (h1 r hr), fun r hr => (hS _).2 (h2 r hr)⟩⟩

theorem mat_shift {s t : ℝ} (d : ℝ) (h : Mat x y s t) :
    Mat (fun r => x (r + d)) (fun r => y (r + d)) (s - d) (t - d) := by
  obtain ⟨e, he⟩ := h
  let a : ∀ s : ℝ, Ici (s - d) ≃o Ici s := fun s =>
    { toFun := fun r => ⟨r + d, by have := mem_Ici.1 r.2; exact mem_Ici.2 (by linarith)⟩
      invFun := fun r => ⟨r - d, by have := mem_Ici.1 r.2; exact mem_Ici.2 (by linarith)⟩
      left_inv := fun r => Subtype.ext (by simp)
      right_inv := fun r => Subtype.ext (by simp)
      map_rel_iff' := fun {p q} => by
        show (p : ℝ) + d ≤ q + d ↔ (p : ℝ) ≤ q
        exact add_le_add_iff_right d }
  refine ⟨((a s).trans e).trans (a t).symm, fun r => ?_⟩
  show y ((e (a s r) : ℝ) - d + d) = x (r + d)
  rw [sub_add_cancel]; exact he (a s r)

theorem joined_shift (d : ℝ) : Joined (fun r => x (r + d)) (fun r => y (r + d)) S ↔ Joined x y S := by
  have key : ∀ (d : ℝ) {x y : ℝ → ℂ}, Joined x y S → Joined (fun r => x (r + d)) (fun r => y (r + d)) S := by
    rintro d x y ⟨s, t, h, h1, h2⟩
    exact ⟨s - d, t - d, mat_shift d h, fun r hr => h1 _ (by linarith), fun r hr => h2 _ (by linarith)⟩
  refine ⟨fun h => ?_, key d⟩
  have := key (-d) h
  simpa using this

/-! ### Joined paths are a projection of a closed set -/

/-- The match of two terminal parts, extended to the line, with its inverse. -/
structure Wit (S : Set ℂ) (x y : ℝ → ℂ) (s t : ℝ) (φ ψ : ℝ → ℝ) : Prop where
  left : ∀ r, ψ (φ r) = r
  right : ∀ r, φ (ψ r) = r
  mono : ∀ a b, a ≤ b → φ a ≤ φ b
  base : φ s = t
  fol : ∀ r, y (φ (max r s)) = x (max r s)
  inx : ∀ r, x (min r s) ∈ S
  iny : ∀ r, y (min r t) ∈ S

theorem Wit.joined {s t : ℝ} {φ ψ : ℝ → ℝ} (h : Wit S x y s t φ ψ) : Joined x y S := by
  have hm : StrictMono φ := Monotone.strictMono_of_injective (fun a b => h.mono a b)
    (Function.LeftInverse.injective h.left)
  refine ⟨s, t, ⟨
    { toFun := fun r => ⟨φ r, by have := h.mono s r r.2; rwa [h.base] at this⟩
      invFun := fun q => ⟨ψ q, by
        have h1 : φ s ≤ φ (ψ q) := by rw [h.base, h.right]; exact q.2
        exact hm.le_iff_le.1 h1⟩
      left_inv := fun r => Subtype.ext (h.left r)
      right_inv := fun r => Subtype.ext (h.right r)
      map_rel_iff' := fun {p q} => hm.le_iff_le }, fun r => ?_⟩, fun r hr => ?_, fun r hr => ?_⟩
  · have := h.fol r
    rwa [max_eq_left (mem_Ici.1 r.2)] at this
  · have := h.inx r
    rwa [min_eq_left hr] at this
  · have := h.iny r
    rwa [min_eq_left hr] at this

theorem exists_wit (h : Joined x y S) : ∃ s t, ∃ φ ψ : C(ℝ, ℝ), Wit S x y s t φ ψ := by
  classical
  obtain ⟨s, t, ⟨e, he⟩, h1, h2⟩ := h
  let f : ℝ → ℝ := fun r => if hr : s ≤ r then e ⟨r, hr⟩ else r - s + t
  let g : ℝ → ℝ := fun q => if hq : t ≤ q then e.symm ⟨q, hq⟩ else q - t + s
  have f1 : ∀ r (hr : s ≤ r), f r = e ⟨r, hr⟩ := fun r hr => dite_eq_left hr
  have f2 : ∀ r, ¬ s ≤ r → f r = r - s + t := fun r hr => dite_eq_right hr
  have g1 : ∀ q (hq : t ≤ q), g q = e.symm ⟨q, hq⟩ := fun q hq => dite_eq_left hq
  have g2 : ∀ q, ¬ t ≤ q → g q = q - t + s := fun q hq => dite_eq_right hq
  have hf : StrictMono f := fun a b hab => by
    by_cases ha : s ≤ a
    · rw [f1 a ha, f1 b (ha.trans hab.le)]
      exact e.strictMono (show (⟨a, ha⟩ : Ici s) < ⟨b, _⟩ from hab)
    · by_cases hb : s ≤ b
      · rw [f2 a ha, f1 b hb]
        have : t ≤ e ⟨b, hb⟩ := (e ⟨b, hb⟩).2
        linarith [not_le.1 ha]
      · rw [f2 a ha, f2 b hb]; linarith
  have hfg : Function.RightInverse g f := fun q => by
    by_cases hq : t ≤ q
    · have h3 : s ≤ (e.symm ⟨q, hq⟩ : ℝ) := (e.symm ⟨q, hq⟩).2
      rw [g1 q hq, f1 _ h3]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
    · rw [g2 q hq, f2 _ (by linarith [not_le.1 hq])]; ring
  let E : ℝ ≃o ℝ := hf.orderIsoOfRightInverse f g hfg
  refine ⟨s, t, ⟨f, E.continuous⟩, ⟨g, E.symm.continuous⟩, ⟨fun r => E.symm_apply_apply r, hfg,
    fun a b hab => hf.monotone hab, ?_, fun r => ?_, fun r => h1 _ (min_le_right _ _),
    fun r => h2 _ (min_le_right _ _)⟩⟩
  · show f s = t
    rw [f1 s le_rfl]; exact iso_base e
  · show y (f (max r s)) = _
    rw [f1 _ (le_max_right r s)]; exact he ⟨max r s, le_max_right r s⟩

/-- The pairs of joined paths. -/
def joinSet (S : Set ℂ) : Set (C(ℝ, ℂ) × C(ℝ, ℂ)) := {p | Joined p.1 p.2 S}

theorem isClosed_wit (hS : IsClosed S) :
    IsClosed {p : (C(ℝ, ℂ) × C(ℝ, ℂ)) × (ℝ × ℝ × C(ℝ, ℝ) × C(ℝ, ℝ)) |
      Wit S p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
  let Z := (C(ℝ, ℂ) × C(ℝ, ℂ)) × (ℝ × ℝ × C(ℝ, ℝ) × C(ℝ, ℝ))
  have c1 : IsClosed {p : Z | ∀ r, p.2.2.2.2 (p.2.2.2.1 r) = r} := by
    rw [ofPred_forall]; exact isClosed_iInter fun r => isClosed_eq (by fun_prop) (by fun_prop)
  have c2 : IsClosed {p : Z | ∀ r, p.2.2.2.1 (p.2.2.2.2 r) = r} := by
    rw [ofPred_forall]; exact isClosed_iInter fun r => isClosed_eq (by fun_prop) (by fun_prop)
  have c3 : IsClosed {p : Z | ∀ a b : ℝ, a ≤ b → p.2.2.2.1 a ≤ p.2.2.2.1 b} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)
  have c4 : IsClosed {p : Z | p.2.2.2.1 p.2.1 = p.2.2.1} := isClosed_eq (by fun_prop) (by fun_prop)
  have c5 : IsClosed {p : Z | ∀ r, p.1.2 (p.2.2.2.1 (max r p.2.1)) = p.1.1 (max r p.2.1)} := by
    rw [ofPred_forall]; exact isClosed_iInter fun r => isClosed_eq (by fun_prop) (by fun_prop)
  have c6 : IsClosed {p : Z | ∀ r, p.1.1 (min r p.2.1) ∈ S} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun r => hS.preimage (show Continuous fun p : Z => p.1.1 (min r p.2.1) by fun_prop)
  have c7 : IsClosed {p : Z | ∀ r, p.1.2 (min r p.2.2.1) ∈ S} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun r => hS.preimage (show Continuous fun p : Z => p.1.2 (min r p.2.2.1) by fun_prop)
  convert c1.inter (c2.inter (c3.inter (c4.inter (c5.inter (c6.inter c7))))) using 1
  ext p
  exact ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ⟨a1, a2, a3, a4, a5, a6, a7⟩,
    fun ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ⟨a1, a2, a3, a4, a5, a6, a7⟩⟩

theorem analytic_joined (hS : IsClosed S) : AnalyticSet (joinSet S) := by
  have := polish_cc
  have := polish_cr
  have h1 := N29_12Fin.analytic_proj (isClosed_wit hS).analyticSet
  convert h1 using 1
  ext p
  exact ⟨fun h => by obtain ⟨s, t, φ, ψ, hw⟩ := exists_wit h; exact ⟨(s, t, φ, ψ), hw⟩,
    fun ⟨_, hw⟩ => hw.joined⟩

/-! ### The joining events -/

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

theorem null_joined (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z w : ℂ) (hS : IsClosed S) :
    NullMeasurableSet {h | Joined (ln F θ z h) (ln F θ w h) S} (plaw (sd k)) := by
  have := isProb_plaw (good hk)
  have := polish_cc
  have hm : ∀ z, Measurable fun h : PlaneField => pathOf z (ray F θ z h) := fun z =>
    (measurable_pathOf z).comp (hF.1.comp (measurable_nf _ _ _))
  have h1 : NullMeasurableSet ((fun h => (pathOf z (ray F θ z h), pathOf w (ray F θ w h))) ⁻¹' joinSet S)
      (plaw (sd k)) := null_preimage ((hm z).prodMk (hm w)).aemeasurable fun μ _ =>
    InteractingSLE.analyticSet_nullMeasurableSet (analytic_joined hS) μ
  refine h1.congr ?_
  filter_upwards [ae_ray hk hF θ z, ae_ray hk hF θ w] with h h2 h3
  have e2 : ⇑(pathOf z (ray F θ z h)) = ln F θ z h := funext fun t => pathOf_eq h2.full.st.1 t
  have e3 : ⇑(pathOf w (ray F θ w h)) = ln F θ w h := funext fun t => pathOf_eq h3.full.st.1 t
  show Joined _ _ S = Joined _ _ S
  rw [e2, e3]

/-- No ray from the list `Y` is joined to the ray from `x` in `S`. -/
def loneSet (F : WPField (sd k).r → PlaneRay) (θ : ℝ) (x : ℂ) (Y : ℕ → ℂ) (S : Set ℂ) : Set PlaneField :=
  {h | ∀ n, ¬ Joined (ln F θ x h) (ln F θ (Y n) h) S}

theorem null_lone (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (x : ℂ) (Y : ℕ → ℂ) (hS : IsClosed S) :
    NullMeasurableSet (loneSet F θ x Y S) (plaw (sd k)) := by
  have : loneSet F θ x Y S = ⋂ n, {h | Joined (ln F θ x h) (ln F θ (Y n) h) S}ᶜ := by
    ext h; simp [loneSet]
  rw [this]
  exact NullMeasurableSet.iInter fun n => (null_joined hk hF θ x (Y n) hS).compl

theorem lone_move (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (x : ℂ) (Y : ℕ → ℂ) (R : ℝ) :
    plaw (sd k) (loneSet F θ x (fun n => x + Y n) (closedBall x R)) =
      plaw (sd k) (loneSet F θ 0 Y (closedBall 0 R)) := by
  have hm : Measurable fun h : PlaneField => (nf (sd k).r x 0 h).rep :=
    (N21_2.measurable_rep (N21_2.seed_r_pos (good hk))).comp (measurable_nf _ _ _)
  have hp : MeasurePreserving (fun h : PlaneField => (nf (sd k).r x 0 h).rep) (plaw (sd k))
      (plaw (sd k)) := ⟨hm, law_rep_nf (good hk) x 0⟩
  rw [← hp.measure_preimage (null_lone hk hF θ 0 Y isClosed_closedBall)]
  congr 1
  ext h
  refine forall_congr' fun n => not_congr ?_
  have e1 : (fun w => w + x) ∘ ln F θ 0 (nf (sd k).r x 0 h).rep = ln F θ x h :=
    funext fun r => (ln_move hk θ x 0 h r).trans (by rw [zero_add])
  have e2 : (fun w => w + x) ∘ ln F θ (Y n) (nf (sd k).r x 0 h).rep = ln F θ (x + Y n) h :=
    funext fun r => (ln_move hk θ x (Y n) h r).trans (by rw [add_comm])
  rw [← e1, ← e2]
  exact joined_map (add_left_injective x) fun u => by simp [mem_closedBall, dist_eq_norm]

theorem lone_dil (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ c C : ℝ) (Y : ℕ → ℂ) :
    plaw (sd k) (loneSet F θ 0 (fun n => Real.exp c * Y n) (closedBall 0 (Real.exp c * C))) =
      plaw (sd k) (loneSet F θ 0 Y (closedBall 0 C)) := by
  have hp := dilP_law hk c
  rw [← hp.measure_preimage (null_lone hk hF θ 0 Y isClosed_closedBall)]
  refine measure_congr ?_
  filter_upwards [ln_dil hk hF θ c 0, ae_all_iff.2 fun n => ln_dil hk hF θ c (Y n)] with h h1 h2
  refine propext (forall_congr' fun n => not_congr ?_)
  have e1 : (fun u => (Real.exp c : ℂ) * u) ∘ ln F θ 0 (dilP k c h) = fun t => ln F θ 0 h (t + c) :=
    funext fun t => (h1 t).trans (by rw [mul_zero])
  have e2 : (fun u => (Real.exp c : ℂ) * u) ∘ ln F θ (Y n) (dilP k c h) =
      fun t => ln F θ (Real.exp c * Y n) h (t + c) := funext (h2 n)
  rw [← joined_shift c, ← e1, ← e2]
  refine joined_map (mul_right_injective₀ (exp_ne c)) fun u => ?_
  rw [mem_closedBall, mem_closedBall, dist_zero_right, dist_zero_right, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos c).le]
  exact mul_le_mul_iff_right₀ (Real.exp_pos c)

/-- **Piece T2 of node 31.1: the joining events are measurable up to null sets, and invariant.** -/
theorem joinedLaw : JoinedLaw := fun hk _ hF θ =>
  ⟨fun z w _ hS => null_joined hk hF θ z w hS, fun x c C Y =>
    (lone_move hk hF θ x (fun n => Real.exp c * Y n) (Real.exp c * C)).trans (lone_dil hk hF θ c C Y)⟩

end IGBlueprint.Lib.N31_1Fin
