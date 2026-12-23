import IGBlueprint.Lib.N25_2Harm
import IGBlueprint.Lib.N28_2FinRep
import IGBlueprint.Lib.N28_2FinDom
import IGBlueprint.Lib.N26_1FinMain

/-!
# Node 28.2: ordinary representatives almost surely

`Cast`: the joint situation (a conical ray, and an ordinary family over the zero-boundary field of a
proper window `V`, whose law is only dominated, with one common field in `O`). `Cast.rep`: almost
surely every live visit in `O` on the given sheet is followed by one helper of the family, from the
frozen 22.1, 23.1, 27.5, and from `Persistence` and `ConicalHelpers`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint N25_6Fin

/-! ### Rational discs -/

/-- The disc with rational data. -/
def ratC (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩

theorem exists_ratball {O : Set ℂ} (hO : IsOpen O) {x z : ℂ} (hx : x ∈ O) (hxz : x ≠ z) :
    ∃ (q : ℚ × ℚ) (ρ : ℚ), 0 < (ρ : ℝ) ∧ Metric.ball (ratC q) ρ ⊆ O ∧
      z ∉ Metric.ball (ratC q) ρ ∧ x ∈ Metric.ball (ratC q) ρ := by
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 (hO.inter isOpen_compl_singleton) x ⟨hx, hxz⟩
  obtain ⟨ρ, hρ0, hρ⟩ := exists_rat_btwn (half_pos hε)
  obtain ⟨q1, h1, h1'⟩ := exists_rat_btwn (show x.re - ρ / 2 < x.re by linarith)
  obtain ⟨q2, h2, h2'⟩ := exists_rat_btwn (show x.im - ρ / 2 < x.im by linarith)
  have hd : dist x (ratC (q1, q2)) < ρ := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : |(x - ratC (q1, q2)).re| < ρ / 2 := by
      rw [abs_lt]; constructor <;> simp only [ratC, Complex.sub_re] <;> linarith
    have e2 : |(x - ratC (q1, q2)).im| < ρ / 2 := by
      rw [abs_lt]; constructor <;> simp only [ratC, Complex.sub_im] <;> linarith
    linarith
  have hsub : Metric.ball (ratC (q1, q2)) ρ ⊆ O ∩ {z}ᶜ := fun w hw => hεO (by
    rw [Metric.mem_ball] at hw ⊢
    have := dist_triangle w (ratC (q1, q2)) x
    rw [dist_comm (ratC (q1, q2)) x] at this
    linarith)
  exact ⟨(q1, q2), ρ, hρ0, fun w hw => (hsub hw).1, fun h => (hsub h).2 rfl, hd⟩

theorem points_ball (q : ℂ) (ρ : ℝ) : points (ballWin q ρ) = Metric.ball q ρ :=
  N25_2.points_ballWin q ρ

/-! ### The joint situation -/

variable {Ω S W : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace W]

structure Cast (J : Measure W) (P : Measure Ω) (Λ : Measure S) (X : W → Ω) (Y : W → S) (k : ℝ)
    (b : Background) (p : Seed) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → Ray) (O : Window) (l : Sheet)
    (V : Window) (z : ℕ → ℂ) (φ : ℝ) (g : S → Fld V) (δ : S → ℕ → Ray) : Prop where
  prob : IsProbabilityMeasure J
  mX : Measurable X
  mY : Measurable Y
  lX : J.map X = P
  lY : J.map Y ≪ Λ
  sheet : OnSheet P k b p θ h γ O l
  fam : OrdinaryFamily (.proper V 0) k Λ z (fun _ => φ) g δ
  mg : Measurable g
  mδ : Measurable δ
  field : ∀ᵐ w ∂J, restrictField O (g (Y w)) = l.field O p (h (X w))
  le : O ≤ V
  dom : P.map (fun x => l.field O p (h x)) ≪ Λ.map fun e => restrictField O (g e)
  law : ∃ (κ : Kernel (Fld O) S) (_ : IsMarkovKernel κ) (F : Ω → Fld O) (hF : Measurable F),
    (Λ.map fun e => (restrictField O (g e), e)) = (Λ.map fun e => restrictField O (g e)) ⊗ₘ κ ∧
    (fun x => l.field O p (h x)) =ᵐ[P] F ∧ J.map (fun w => (X w, Y w)) = P ⊗ₘ κ.comap F hF

namespace Cast

variable {J : Measure W} {P : Measure Ω} {Λ : Measure S} {X : W → Ω} {Y : W → S} {k : ℝ}
  {b : Background} {p : Seed} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} {O : Window} {l : Sheet}
  {V : Window} {z : ℕ → ℂ} {φ : ℝ} {g : S → Fld V} {δ : S → ℕ → Ray}

/-- A fact which holds under every coupling holds in the joint situation. -/
theorem transfer (C : Cast J P Λ X Y k b p θ h γ O l V z φ g δ) {q : Ω × S → Prop}
    (hq : ∀ Q : Measure (Ω × S), IsProbabilityMeasure Q → Q.map Prod.fst = P →
      Q.map Prod.snd = Λ → ∀ᵐ e ∂Q, q e) : ∀ᵐ w ∂J, q (X w, Y w) := by
  have := C.prob
  have hP : IsProbabilityMeasure P := C.lX ▸ inferInstance
  have hΛ : IsProbabilityMeasure Λ := C.fam.2.2.1
  have hm : Measurable fun w => (X w, Y w) := C.mX.prodMk C.mY
  refine ae_of_ae_map hm.aemeasurable (ae_of_couplings P Λ _ ?_ ?_ hq)
  · rw [Measure.map_map measurable_fst hm]
    exact (show J.map X = P from C.lX) ▸ Measure.AbsolutelyContinuous.rfl
  · rw [Measure.map_map measurable_snd hm]
    exact C.lY

theorem fine_left (h22 : Frozen22_1) (h23 : Frozen23_1) (hk : k < 4)
    (C : Cast J P Λ X Y k b p θ h γ O l V z φ g δ) :
    ∀ᵐ w ∂J, Fine (around b.U l.z) (γ (X w)) := by
  have h1 := ae_fine h22 h23 C.sheet.1 (C.sheet.2.1 ▸ hk) C.sheet.2.2.1 C.sheet.2.2.2.2.1
  rw [← C.lX] at h1
  exact ae_of_ae_map C.mX.aemeasurable h1

theorem fine_right (h22 : Frozen22_1) (h23 : Frozen23_1)
    (C : Cast J P Λ X Y k b p θ h γ O l V z φ g δ) :
    ∀ᵐ w ∂J, ∀ i, Fine (around V (z i)) (δ (Y w) i) := by
  refine ae_all_iff.2 fun i => ?_
  have h1 := ae_fine h22 h23 (N26_1Fin.flow_good k C.fam.1) C.fam.1.2 C.fam.2.1
    (C.fam.2.2.2.2.1 i)
  exact ae_of_ae_map C.mY.aemeasurable (C.lY.ae_le h1)

/-- The two samples as they stand on one sheet, under a coupling. -/
theorem sheets (C : Cast J P Λ X Y k b p θ h γ O l V z φ g δ) {Q : Measure (Ω × S)}
    (h1 : Q.map Prod.fst = P) (h2 : Q.map Prod.snd = Λ) {B : Window} (hB : B ≤ O) {j : Sheet} {i : ℕ}
    (hjz : j.z = z i) (hj : j.over B) :
    OnSheet Q k b p θ (fun e => h e.1) (fun e => γ e.1) B l ∧
      OnSheet Q k (.proper V 0) (.flow k 0 0) φ (fun e => g e.2) (fun e => δ e.2 i) B j := by
  have h3 := onSheet_comp measurable_fst h1 C.sheet
  refine ⟨⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, hB.trans C.sheet.2.2.2.2.2.1,
    over_mono hB C.sheet.2.2.2.2.2.2⟩, N26_1Fin.flow_good k C.fam.1, rfl, C.fam.2.1,
    hasLawOn_comp measurable_snd h2 C.fam.2.2.2.1, ?_, hB.trans C.le, hj⟩
  rw [hjz]
  exact raySample_comp measurable_snd h2 (C.fam.2.2.2.2.1 i)

/-- The frozen 27.5 for the conical ray and one helper, in a small disc. -/
theorem rule (h275 : Frozen27_5) (C : Cast J P Λ X Y k b p θ h γ O l V z φ g δ)
    {T : GatePair → Set HField} (hT : Typical k T) {B : Window} (hB : B ≤ O) {j : Sheet} {i : ℕ}
    (hjz : j.z = z i) (hj : j.over B) :
    ∀ᵐ w ∂J, ∀ (m n : ℤ) (s t : ℝ),
      (Passage.fromRay b.U l.z (γ (X w)) p θ m).freshAt
        (Passage.fromRay V (z i) (δ (Y w) i) (.flow k 0 0) φ n) s t →
      (Passage.fromRay b.U l.z (γ (X w)) p θ m).pos s ∈ points B → l.marked b.U (γ (X w)) s m →
      j.marked V (δ (Y w) i) t n →
        LocalRule k T (l.field B p (h (X w))) (Passage.fromRay b.U l.z (γ (X w)) p θ m)
          (Passage.fromRay V (z i) (δ (Y w) i) (.flow k 0 0) φ n) s t := by
  have h1 := C.transfer (fun Q hQ q1 q2 => h275 Q k B b (.proper V 0) p (.flow k 0 0) l j θ φ _ _ _ _
    C.fam.1 hQ (C.sheets q1 q2 hB hjz hj).1 (C.sheets q1 q2 hB hjz hj).2 T hT)
  filter_upwards [h1, C.field] with w hw he
  have h2 : l.field B p (h (X w)) = j.field B (.flow k 0 0) (g (Y w)) := by
    have e := congrArg (restrictField B) he
    rw [restrict_field hB C.sheet.2.2.2.2.2.1 C.sheet.2.2.2.2.2.2] at e
    rw [flow_field C.fam.1.1]
    exact e.symm.trans (restrict_restrict hB C.le _)
  have h3 := hw h2
  rw [hjz] at h3
  exact h3

/-- The joint law of the conical experiment and of the family. -/
theorem joint (C : Cast J P Λ X Y k b p θ h γ O l V z φ g δ) (hρ : p.ρ < avoid k) (hlz : l.z = 0)
    (hz : denseList V z) :
    JointLaw (J.map fun w => (X w, Y w)) P Λ k b p θ h γ O l V z φ g δ := by
  have := C.prob
  exact ⟨C.lX ▸ inferInstance, hρ, hlz, C.sheet, C.fam, hz, C.mg, C.mδ, C.le, C.dom, C.law⟩

theorem of_joint (C : Cast J P Λ X Y k b p θ h γ O l V z φ g δ) {q : Ω × S → Prop}
    (hq : ∀ᵐ e ∂J.map (fun w => (X w, Y w)), q e) : ∀ᵐ w ∂J, q (X w, Y w) :=
  ae_of_ae_map (C.mX.prodMk C.mY).aemeasurable hq

/-- `Persistence` for the conical ray and one helper, in a small disc. -/
theorem persist (hPe : Persistence k) (hρ : p.ρ < avoid k) (hlz : l.z = 0) (hz : denseList V z)
    (C : Cast J P Λ X Y k b p θ h γ O l V z φ g δ) {B : Window} (hB : B ≤ O) {j : Sheet} {i : ℕ}
    (hjz : j.z = z i) (hj : j.over B) :
    ∀ᵐ w ∂J, ∀ (m n : ℤ) (s t : ℝ),
      (Passage.fromRay b.U l.z (γ (X w)) p θ m).localArc s →
      ¬ (Passage.fromRay b.U l.z (γ (X w)) p θ m).fresh s →
      (Passage.fromRay V (z i) (δ (Y w) i) (.flow k 0 0) φ n).fresh t →
      (Passage.fromRay b.U l.z (γ (X w)) p θ m).pos s =
        (Passage.fromRay V (z i) (δ (Y w) i) (.flow k 0 0) φ n).pos t →
      (Passage.fromRay b.U l.z (γ (X w)) p θ m).pos s ∈ points B → l.marked b.U (γ (X w)) s m →
      j.marked V (δ (Y w) i) t n →
      (Passage.fromRay b.U l.z (γ (X w)) p θ m).matchedIn
        (Passage.fromRay V (z i) (δ (Y w) i) (.flow k 0 0) φ n) k s t →
      (Passage.fromRay b.U l.z (γ (X w)) p θ m).matchedOut
        (Passage.fromRay V (z i) (δ (Y w) i) (.flow k 0 0) φ n) k s t :=
  C.of_joint (hPe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (C.joint hρ hlz hz) B j i hB hjz hj)

end Cast

end IGBlueprint.Lib.N28_2Fin
