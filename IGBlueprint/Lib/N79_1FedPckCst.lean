import IGBlueprint.Lib.N79_1FedPckDet
import IGBlueprint.Lib.N79_1FedPckCor

/-!
# Node 79.1, the pocket theorem for constant data

`const_gates`: for constant data between the critical heights, at each contact `Y` of the line `L` from `v` with the real line at a positive time, and each excursion of `L`
which begins or ends at `Y`, a line from a point of a given countable dense set makes a gate near `Y`, whose foot is off a given null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good contacts contacts_compact contact_order)
open IGBlueprint.Lib.N62_6Fin
open IGBlueprint.Lib.N62_6Fin.Qk
open IGBlueprint.Lib.N62_7Fin (Clk)

variable {p : Pocket} {c d : Curve} {k c₀ φ v z Y ρ : ℝ} {σ : Side}

theorem trn_real (x a : ℝ) : translate (x:ℂ) (realPt a) = realPt (a + x) := by
  show pt ((a:ℂ) + x) = pt ((a + x : ℝ) : ℂ); congr 1; push_cast; ring

theorem trn_comp (x y : ℝ) (q : Sph) : translate (x:ℂ) (translate (y:ℂ) q) = translate ((y + x : ℝ) : ℂ) q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe w => show pt (w + y + x) = pt (w + ((y + x : ℝ) : ℂ)); congr 1; push_cast; ring

theorem trn_half (x : ℝ) {q : Sph} (h : q ∈ half) : translate (x:ℂ) q ∈ half := by
  obtain ⟨w, hw, rfl⟩ := h
  have h1 : 0 < w.im := hw
  exact ⟨w + x, by show 0 < (w + (x:ℂ)).im; simpa using h1, rfl⟩

theorem trn_half_iff (x : ℝ) {q : Sph} : translate (x:ℂ) q ∈ half ↔ q ∈ half := by
  refine ⟨fun h => ?_, trn_half x⟩
  have h1 := trn_half (-x) h
  rw [trn_comp] at h1
  have e : translate ((x + -x : ℝ) : ℂ) q = q := by
    rw [add_neg_cancel]
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w => show pt (w + ((0:ℝ):ℂ)) = pt w; simp
  rwa [e] at h1

theorem trn_inj (x : ℝ) : Function.Injective (translate (x:ℂ)) := fun q q' h => by
  have h1 := congrArg (translate ((-x : ℝ) : ℂ)) h
  rw [trn_comp, trn_comp] at h1
  have e : ∀ q : Sph, translate ((x + -x : ℝ) : ℂ) q = q := fun q => by
    rw [add_neg_cancel]
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w => show pt (w + ((0:ℝ):ℂ)) = pt w; simp
  rwa [e, e] at h1

/-- **The gate at a corner of a pocket.** -/
theorem corner_gate (hd : Good d) (hp : p.ofChord c) (hb : realPt (z - v) ∈ p.base) {t r : ℝ} (ht : t ∈ unitInterval) {S U : Set Sph}
    (hrt : translate ((z - v : ℝ) : ℂ) (d.run t) = c.run r) (hin : ∀ s ∈ Icc 0 t, translate ((z - v : ℝ) : ℂ) (d.run s) ∈ U)
    (hfree : ∀ s ∈ Ico 0 t, translate ((z - v : ℝ) : ℂ) (d.run s) ∉ c.trace) (hrh : c.run r ∈ half) (hrS : c.run r ∈ S)
    (hU : ∀ q ∈ U, translate (v:ℂ) q ∈ pt '' ball (Y:ℂ) ρ) :
    ∃ f, realPt (f - v) ∈ p.base ∧ (f = z ∨ ∃ a t : ℝ, 0 < a ∧ a < t ∧ t ≤ 1 ∧ d.run a = realPt (f - z) ∧ ∀ u ∈ Ioo a t, d.run u ∈ half) ∧
      HasGate (translate (v:ℂ) '' c.trace) (translate (v:ℂ) '' S) (fun w => translate (z:ℂ) (d.run w)) Y ρ f := by
  have hE : ∀ w, translate (v:ℂ) (translate ((z - v : ℝ) : ℂ) (d.run w)) = translate (z:ℂ) (d.run w) := fun w => by rw [trn_comp, sub_add_cancel]
  have hct := N5_2.continuous_translate ((z - v : ℝ) : ℂ)
  have hpole : ∀ s ∈ Icc 0 t, translate ((z - v : ℝ) : ℂ) (d.run s) ≠ pole := fun s hs e => by
    obtain ⟨w, -, hw⟩ := hU _ (hin s hs)
    rw [e] at hw; exact OnePoint.coe_ne_infty _ hw
  obtain ⟨a, ha, g, hg, hgb, hgh⟩ := foot_of hp (D := fun s => translate ((z - v : ℝ) : ℂ) (d.run s)) (hct.comp (run_c d)).continuousOn
    (by show translate _ (d.run 0) ∈ _; rw [show d.run 0 = pt 0 from hd.2.1]; simpa [realPt, translate, atInfinity, pt] using hb)
    (fun s hs => N5_2L.translate_closure (Complex.ofReal_im (z - v)) (hd.2.2.2 ⟨s, hs, rfl⟩)) ht hfree hpole (by show translate _ (d.run t) ∈ _; rw [hrt]; exact hrh)
  have hoff : ∀ u ∈ Ico 0 t, translate (z:ℂ) (d.run u) ∉ translate (v:ℂ) '' c.trace := by
    rintro u hu ⟨q, hq, he⟩
    rw [← hE] at he
    exact hfree u hu (trn_inj v he ▸ hq)
  have hga : d.run a = realPt (g + v - z) := by
    refine trn_inj (z - v) ?_
    rw [trn_real]; exact hg.trans (by congr 1; ring)
  refine ⟨g + v, by rw [add_sub_cancel_right]; exact hgb, ?_, a, t, ha.1, ha.2, ?_, ?_, hoff a ha, fun u hu => ⟨?_, hoff u ⟨ha.1.trans hu.1.le, hu.2⟩⟩, ?_, ?_, fun u hu => ?_⟩
  · rcases ha.1.eq_or_lt with h | h
    · left
      rw [← h, show d.run 0 = pt 0 from hd.2.1, show pt 0 = realPt 0 by simp [realPt]] at hga
      have : (0:ℝ) = g + v - z := by exact_mod_cast OnePoint.coe_injective hga
      linarith
    · exact .inr ⟨a, t, h, ha.2, ht.2, hga, fun u hu => (trn_half_iff _).1 (hgh u hu)⟩
  · refine lt_of_le_of_ne ht.2 fun e => hpole t ⟨ht.1, le_rfl⟩ ?_
    rw [e, show d.run 1 = pole from hd.2.2.1]; rfl
  · show translate (z:ℂ) (d.run a) = _
    rw [hga, trn_real]; congr 1; ring
  · exact trn_half z ((trn_half_iff _).1 (hgh u hu))
  · exact ⟨_, hrS, by rw [← hrt]; exact hE t⟩
  · have := trn_half v hrh; rw [← hrt, hE] at this; exact this
  · have := hU _ (hin u hu); rw [hE] at this; exact this

/-- The contacts with a ray are unbounded, when there is one, and the excursions do not start in `N`. -/
def CtsFact (v : ℝ) (N : Set ℝ) (c : Curve) (s : Side) : Prop :=
  ((∃ a > 0, a ∈ Cts s c) → ∀ R : ℝ, ∃ a > R, a ∈ Cts s c) ∧
    ∀ a b : ℝ, 0 < a → a < b → a ∈ Cts s c → (∀ x ∈ Ioo a b, x ∉ Cts s c) → s.sign * a + v ∉ N

/-- The contacts of a line with constant data. -/
theorem ae_line_cts (hk : flowing k) (hC : |c₀ + φ * chi k| < lam k) (v : ℝ) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ h ∂(two c₀ c₀).law, Good (chd (two c₀ c₀) k v φ h) ∧ ∀ s : Side,
      CtsFact v N (chd (two c₀ c₀) k v φ h) s := by
  have hb := two_valid c₀ c₀
  have hl := legal_two hk.1 hC v
  have hw := N5_2.ready_of_legal hl
  have hm := two_marks (k := k) c₀ v φ
  have h1 : ∀ᵐ c ∂chordal k ((two c₀ c₀).word k v φ), ∀ s : Side, CtsFact v N c s := by
    have hN' : ∀ s : Side, volume {a : ℝ | s.sign * a + v ∈ N} = 0 := fun s => by
      have hs : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
      have e : {a : ℝ | s.sign * a + v ∈ N} = (fun a => s.sign * a) ⁻¹' ((fun a => a + v) ⁻¹' N) := rfl
      rw [e, Real.volume_preimage_mul_left hs, measure_preimage_add_right, hN, mul_zero]
    have h2 := fun s => (ae_unb hk hw hm s).and (ae_open_off hk hw hm s (hN' s))
    filter_upwards [h2 .left, h2 .right] with c a1 a2
    exact fun s => match s with | .left => a1 | .right => a2
  rw [← N15_6.paired_fst hk.1 hl.1] at h1
  filter_upwards [ae_facts hk hb hl, line_ae hk hb (Q := fun p => ∀ s : Side, CtsFact v N p.1 s) (ae_of_ae_map measurable_fst.aemeasurable h1)] with h a1 a2
  exact ⟨a1.1, a2⟩

/-- **The foot is off the null set.** -/
theorem foot_off (hd : Good d) {N : Set ℝ} (hzN : z ∉ N)
    (hopen : ∀ s : Side, ∀ a b : ℝ, 0 < a → a < b → a ∈ Cts s d → (∀ x ∈ Ioo a b, x ∉ Cts s d) → s.sign * a + z ∉ N)
    {f : ℝ} (h : f = z ∨ ∃ a t : ℝ, 0 < a ∧ a < t ∧ t ≤ 1 ∧ d.run a = realPt (f - z) ∧ ∀ u ∈ Ioo a t, d.run u ∈ half) : f ∉ N := by
  rcases h with rfl | ⟨a, t, ha, hat, ht, hf, hin⟩
  · exact hzN
  have hne : f - z ≠ 0 := fun e => by
    have h1 : d.run a = d.run 0 := by rw [hf, e, show d.run 0 = pt 0 from hd.2.1]; simp [realPt]
    exact ha.ne' (hd.1 ⟨ha.le, (hat.trans_le ht).le⟩ ⟨le_rfl, zero_le_one⟩ h1)
  obtain ⟨s, hs⟩ : ∃ s : Side, 0 < s.sign * (f - z) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨.left, by simp only [Side.sign]; linarith⟩
    · exact ⟨.right, by simp only [Side.sign]; linarith⟩
  obtain ⟨b, hb, hgap⟩ := gap_after (σ := s) hd ha.le hat ht hs.le hf hin
  have e1 : s.sign * |f - z| = f - z := by rw [← sign_abs' hs.le, ← mul_assoc, N6_6.sign_mul_self, one_mul]
  have h2 := hopen s |f - z| b (abs_pos.2 hne) hb (by show realPt (s.sign * |f - z|) ∈ d.trace; rw [e1, ← hf]; exact ⟨a, ⟨ha.le, (hat.trans_le ht).le⟩, rfl⟩) hgap
  rwa [e1, sub_add_cancel] at h2

end IGBlueprint.Lib.N79_1Fed
