import IGBlueprint.Lib.N31_8FinDefs
import IGBlueprint.Lib.N31_7FinTr
import IGBlueprint.Lib.N28_4FinDimD
import IGBlueprint.Lib.N29_11FinPlane
import IGBlueprint.S28Graph

/-!
# Node 31.8: rays in two plane fields

`planeBanks`: the frozen 31.5 for the plane background, for each pair of dyadic points and for an arbitrary coupling of the two plane
fields.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_11Fin (sd_r)

variable {k θ φ : ℝ}

theorem planeVersion_spec (hk : flowing k) : PlaneVersion (sd k) (planeVersion (sd k)) :=
  Classical.epsilon_spec (IGBlueprint.n28_3 k 0 0 hk (by linarith [chi_pos' hk])).2.2.2.1

theorem rep_law (hk : flowing k) : (wpField (period k)).map ModField.rep = plaw (sd k) := by
  have h1 : (sd k).r = period k := sd_r hk
  rw [plaw, N28_3.plane_background_law (good hk), h1]

theorem dy_eq (n : ℕ) (a b : ℤ) : ((a : ℂ) + b * Complex.I) / 2 ^ n = ((a / 2 ^ n : ℝ) : ℂ) + ((b / 2 ^ n : ℝ) : ℂ) * Complex.I := by
  push_cast; ring

theorem dy_re (n : ℕ) (a b : ℤ) : (a / 2 ^ n : ℝ) = (((a : ℂ) + b * Complex.I) / 2 ^ n).re := by
  rw [dy_eq, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, Complex.ofReal_re]

theorem dy_im (n : ℕ) (a b : ℤ) : (b / 2 ^ n : ℝ) = (((a : ℂ) + b * Complex.I) / 2 ^ n).im := by
  rw [dy_eq, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, Complex.ofReal_im, zero_add]

/-- The seeds of the interfaces are countable. -/
theorem dyadic_countable : (dyadicSeeds ⊤).Countable := by
  refine (countable_range fun q : ℕ × ℤ × ℤ => (⟨q.2.1 / 2 ^ q.1, q.2.2 / 2 ^ q.1⟩ : ℂ)).mono ?_
  rintro z ⟨-, n, a, b, rfl⟩
  exact ⟨(n, a, b), Complex.ext (dy_re n a b) (dy_im n a b)⟩

/-- One ray of a plane field. -/
theorem ae_tame (hk : flowing k) (θ : ℝ) (z : ℂ) : ∀ᵐ h ∂plaw (sd k), Tame k θ h z := by
  have hF := planeVersion_spec hk
  have h1 : ∀ᵐ y ∂entrance (sd k), dimH (range y.1.η) ≤ ENNReal.ofReal (1 + (sd k).q / 8) := by
    have := ae_dimH_range (good hk) hk.2
    rw [← N24_5.Closed.map_fst_entrance (good hk)] at this
    exact ae_of_ae_map measurable_fst.aemeasurable this
  filter_upwards [ae_ray hk hF θ z, ae_read (good hk) hF z (θ * (sd k).σ) h1] with h hn hd
  refine ⟨hn.ridge z, ?_, N31_7Fin.pathStep _ z hn⟩
  have h2 : volume (range (ray (planeVersion (sd k)) θ z h).η) = 0 :=
    volume_zero_of_dimH (d := 1 + k / 8) (by linarith [hk.2]) hd
  have h3 : range (path k θ h z) = (fun v => v + z) '' range (ray (planeVersion (sd k)) θ z h).η := by
    rw [← range_comp]; rfl
  rw [h3, image_add_right, measure_preimage_add_right, h2]

/-- Values on the common window. -/
theorem represents_inf {H₁ H₂ : PlaneField} {A : Set ℂ} {c : ℝ} (h : Represents (H₁ - H₂) A fun _ => c) :
    Represents (restrictField ((⊤ : Window) ⊓ ⊤) H₁ - restrictField ((⊤ : Window) ⊓ ⊤) H₂) A fun _ => c := by
  intro φ hφ
  let ψ : PlaneTest := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  have h1 : ∀ H : PlaneField, restrictField ((⊤ : Window) ⊓ ⊤) H φ = H ψ := fun H => by
    rw [N25_2.restrictField_eq le_top, InteractingSLE.GFF.restrictDist_apply]
    congr 1
    ext v
    exact congrFun (InteractingSLE.GFF.coe_testIncl le_top φ) v
  have h2 := h ψ hφ
  show restrictField _ H₁ φ - restrictField _ H₂ φ = _
  rw [h1, h1]
  exact h2

/-- The frozen rule read on the paths. -/
theorem bankRule_of {A B : Passage} {x y : ℝ → ℂ} (I1 : A.I = univ) (I2 : B.I = univ) (P1 : A.pos = x) (P2 : B.pos = y)
    {H₁ H₂ : PlaneField}
    (hb : A.bankDeltas B (restrictField ((⊤ : Window) ⊓ ⊤) H₁ - restrictField ((⊤ : Window) ⊓ ⊤) H₂) k θ φ) :
    BankRule k θ φ x y (H₁ - H₂) := by
  intro s t u v hal
  have hal' : A.along B s t u v := by
    unfold Passage.along Passage.piece at hal ⊢
    rw [I1, I2, P1, P2]
    exact hal
  obtain ⟨n, hn⟩ := hb s t u v hal'
  refine ⟨n, fun i' hi' j' hj' hij e F hF' R hR y₀ hy₀ => ?_⟩
  have hF2 : F.straight A i' := by
    unfold Flattening.straight at hF' ⊢
    rw [P1]
    exact hF'
  exact (hn i' hi' j' hj' (by rw [P1, P2]; exact hij) e).2 F hF2 R hR (fun v _ => ⟨trivial, trivial⟩) y₀ (represents_inf hy₀)

/-- A sample over a field which is read from another space. -/
theorem sample_over {b : Background} {p : Seed} {P : Measure (Fld b.U)} {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    {h : Ω → Fld b.U} (hm : Measurable h) (hl : Q.map h = P) (z : ℂ) {S : Fld b.U → Ray} (hS : RaySample b p P z θ id S) :
    RaySample b p Q z θ h (fun p => S (h p)) :=
  raySample_comp (X := h) (h := id) (γ := S) hm hl hS

/-- 31.5 for one pair of rays. -/
theorem bank_pair (h31_5 : Frozen31_5) (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) (hQ : IsProbabilityMeasure Q)
    {h g : Ω → PlaneField} (hm : Measurable h) (gm : Measurable g) (hl : Q.map h = plaw (sd k)) (gl : Q.map g = plaw (sd k))
    (z w : ℂ) : ∀ᵐ p ∂Q, BankRule k θ φ (path k θ (h p) z) (path k φ (g p) w) (h p - g p) := by
  have hF := planeVersion_spec hk
  obtain ⟨S, -, hS, hS'⟩ := exists_ray_sample hk hF θ z
  obtain ⟨T, -, hT, hT'⟩ := exists_ray_sample hk hF φ w
  have o1 : ordinarySample Q (.plane (sd k).r) k z θ h (fun p => S (h p)) :=
    ⟨fits_plane hk, ⟨hm.aemeasurable, hl⟩, sample_over (b := .plane (sd k).r) Q hm hl z hS⟩
  have o2 : ordinarySample Q (.plane (sd k).r) k w φ g (fun p => T (g p)) :=
    ⟨fits_plane hk, ⟨gm.aemeasurable, gl⟩, sample_over (b := .plane (sd k).r) Q gm gl w hT⟩
  have key := h31_5 Q hQ k θ φ hk (.plane (sd k).r) (.plane (sd k).r) z w h g (fun p => S (h p)) (fun p => T (g p)) o1 o2
  have n1 := ae_ray hk hF θ z
  have n2 := ae_ray hk hF φ w
  rw [← hl] at hS' n1
  rw [← gl] at hT' n2
  filter_upwards [key, ae_of_ae_map hm.aemeasurable hS', ae_of_ae_map gm.aemeasurable hT', ae_of_ae_map hm.aemeasurable n1,
    ae_of_ae_map gm.aemeasurable n2] with p hp ⟨i, hi⟩ ⟨j, hj⟩ hx hy
  have I1 : (Passage.ray ⊤ z (S (h p)) k θ).I = univ := by rw [hi]; exact hx.dom
  have I2 : (Passage.ray ⊤ w (T (g p)) k φ).I = univ := by rw [hj]; exact hy.dom
  have P1 : (Passage.ray ⊤ z (S (h p)) k θ).pos = path k θ (h p) z := by rw [hi]; exact funext hx.pos_eq
  have P2 : (Passage.ray ⊤ w (T (g p)) k φ).pos = path k φ (g p) w := by rw [hj]; exact funext hy.pos_eq
  exact bankRule_of I1 I2 P1 P2 hp.1

/-- **Step 3.** -/
theorem planeBanks (h31_5 : Frozen31_5) : PlaneBanks := by
  intro k θ φ hk Q hQ q1 q2
  have hr : 0 < period k := by rw [← show (sd k).r = period k from sd_r hk]; exact N21_2.seed_r_pos (good hk)
  have t1 : ∀ z, ∀ᵐ p ∂Q, Tame k θ p.1.rep z := fun z => by
    have := ae_tame hk θ z
    rw [← rep_law hk, ← q1] at this
    exact ae_of_ae_map measurable_fst.aemeasurable (ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable this)
  have t2 : ∀ z, ∀ᵐ p ∂Q, Tame k φ p.2.rep z := fun z => by
    have := ae_tame hk φ z
    rw [← rep_law hk, ← q2] at this
    exact ae_of_ae_map measurable_snd.aemeasurable (ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable this)
  have m1 : Measurable fun p : WPField (period k) × WPField (period k) => p.1.rep := (N21_2.measurable_rep hr).comp measurable_fst
  have m2 : Measurable fun p : WPField (period k) × WPField (period k) => p.2.rep := (N21_2.measurable_rep hr).comp measurable_snd
  have l1 : Q.map (fun p => p.1.rep) = plaw (sd k) := by
    rw [← rep_law hk, ← q1, Measure.map_map (N21_2.measurable_rep hr) measurable_fst]; rfl
  have l2 : Q.map (fun p => p.2.rep) = plaw (sd k) := by
    rw [← rep_law hk, ← q2, Measure.map_map (N21_2.measurable_rep hr) measurable_snd]; rfl
  refine (ae_ball_iff dyadic_countable).2 fun z _ => (ae_ball_iff dyadic_countable).2 fun w _ => ?_
  filter_upwards [t1 z, t2 w, bank_pair h31_5 hk Q hQ m1 m2 l1 l2 z w] with p h1 h2 h3
  exact ⟨h1, h2, h3⟩

end IGBlueprint.Lib.N31_8Fin
