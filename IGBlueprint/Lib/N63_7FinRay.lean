import IGBlueprint.Lib.N63_7FinDefs
import IGBlueprint.Lib.N43_1FinGr
import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.Lib.N43_2FinAsm
import IGBlueprint.Lib.N31_2Fin
import IGBlueprint.Lib.N43_2FinCls
import IGBlueprint.Lib.N43_3FinVerB
import IGBlueprint.Lib.N29_8PropLaw
import IGBlueprint.Lib.N29_12FinLoc
import IGBlueprint.Lib.N42_4FinChd
import IGBlueprint.Lib.N63_6FinRoom
import IGBlueprint.Lib.N28_4FinFld
import IGBlueprint.Lib.N47_2FinPieRay

/-!
# Node 63.7: two launches with one total height

`rayStep`: a ray up to its exit from a window is one function of the field modulo the period (`N43_1Fin.code_sample`), so two launches with
the same total height modulo the period have the same ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_1Fin (Rg mem_around)
open IGBlueprint.Lib.N43_1Fin (Reads code_sample ae_rg_one half_fits codeO)

variable {k θ θ' : ℝ} {b b' : Steps} {z : ℂ}

/-- The law of a field with another height. -/
theorem law_move (hk : 0 < k) (hb : b.valid) (hb' : b'.valid) {c : ℝ} (h : ∀ x, x ∉ b.changes → x ∉ b'.changes → b.value x + c = b'.value x) :
    HasLawOn b.law (fun h => shift h c) b'.law := by
  have h1 : (b.withHeight c).valid := N43_3Fin.valid_height hb c
  have e : (b.withHeight c).word k 0 0 = b'.word k 0 0 :=
    N63_6Fin.word_congr_ae h1 hb' (S := (b.changes : Set ℝ) ∪ b'.changes) (b.changes.finite_toSet.union b'.changes.finite_toSet)
      (fun y hy => h y (fun h' => hy (Or.inl h')) fun h' => hy (Or.inr h')) k
  refine ⟨?_, ?_⟩
  · exact (N42_1Fin.measurable_shift c).aemeasurable
  · rw [N42_4Fin.law_height hb c, ← N42_1Fin.field_word hk h1, e, N42_1Fin.field_word hk hb']

/-- The curve up to the exit from a window is unique. -/
theorem reads_uniq {U W : Window} {γ : Ray} {c c' : Curve} (h : Reads U z γ W c) (h' : Reads U z γ W c') : c = c' := by
  obtain ⟨T, -, h1, h2, h3, rfl⟩ := h
  obtain ⟨T', -, h1', h2', h3', rfl⟩ := h'
  obtain rfl : T = T' := by
    rcases lt_trichotomy T T' with h | h | h
    · exact absurd (h1' T h) h2
    · exact h
    · exact absurd (h1 T' h) h2'
  rfl

/-- The window of the level `n`, moved to the seed. -/
def lv (z : ℂ) (n : ℕ) : Window :=
  ⟨(fun w => w + -z) ⁻¹' points (exhauster (around hWin z) n), (exhauster (around hWin z) n).isOpen.preimage (continuous_id.add continuous_const)⟩

theorem mem_lv {n : ℕ} {w : ℂ} : w ∈ points (lv z n) ↔ w + -z ∈ points (exhauster (around hWin z) n) := Iff.rfl

theorem around_lv (n : ℕ) : around (lv z n) z = exhauster (around hWin z) n := by
  refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
  show w ∈ points (around (lv z n) z) ↔ _
  rw [mem_around, mem_lv, add_neg_cancel_right]; rfl

theorem image_lv (n : ℕ) : points (lv z n) = (fun w => w + z) '' points (exhauster (around hWin z) n) := by
  ext w; rw [mem_lv]
  exact ⟨fun h => ⟨_, h, neg_add_cancel_right _ _⟩, by rintro ⟨v, hv, rfl⟩; rwa [add_neg_cancel_right]⟩

/-- **The geometric codes are the curves up to the exits.** -/
theorem reads_geometry {γ : Ray} {p : Seed} (hr : Rg p (around hWin z) γ) (n : ℕ) :
    Reads hWin z γ (lv z n) (Ray.geometry hWin z γ n) := by
  have hV := hr.ex.1 n
  have h0 := hV.1.1
  have ha := hr.adm n
  have hw := N28_2Fin.walks_of_rg hr
  have hl := ha.leaves_sub h0 subset_rfl
  obtain ⟨h3, h4⟩ := N43_1Fin.trk_level hr z (n := n) le_rfl
  refine ⟨Ray.endTime (around hWin z) γ n, ⟨n, le_rfl⟩, fun t ht => ?_, ?_, h3, ?_⟩
  · rw [mem_lv, add_neg_cancel_right, (hw.read ht.le).2]; exact hl.2 t ht
  · rw [mem_lv, add_neg_cancel_right, (hw.read le_rfl).2]; exact hl.1
  · rw [← h4]; rfl

/-- **The codes are one function of the field modulo the period.** -/
theorem codes_ae (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∀ᵐ h ∂b.law, ∀ n, Ray.geometry hWin z (halfRay k θ b z h) n =
    codeO (.flow k 0 0) z (θ * chi k) (lv z n) (lv z (n+1)) (restrictField (lv z (n+1)) h) := by
  have hgood := N26_1Fin.flow_good k hk
  have hF := N47_2Fin.Pie.planeVersion hk
  have hv := (N43_2Fin.version (θ := θ) hk hb hz).2
  have hrg := ae_rg_one hgood (half_fits hb) hv
  have hP := N43_2Fin.isProb_law hk hb
  obtain ⟨h₀, hr⟩ := hrg.exists
  have hex : Exhausts (around hWin z) (exhauster (around hWin z)) := hr.ex
  have hins : ∀ {A B : Window}, insideCompactly A B → ∀ A' B' : Window, points A' = (fun w => w + z) '' points A →
      points B' = (fun w => w + z) '' points B → insideCompactly A' B' := fun {A B} h A' B' e1 e2 => by
    have hc : closure (points A') = (fun w => w + z) '' closure (points A) := by
      rw [e1]; exact ((Homeomorph.addRight z).image_closure _).symm
    exact ⟨by rw [hc]; exact h.1.image (continuous_id.add continuous_const), by rw [hc, e2]; exact image_mono h.2⟩
  have hU : points hWin = (fun w => w + z) '' points (around hWin z) := by
    ext w; constructor
    · intro hw; exact ⟨w + -z, mem_around.2 (by rwa [neg_add_cancel_right]), neg_add_cancel_right _ _⟩
    · rintro ⟨v, hv, rfl⟩; exact mem_around.1 hv
  have hcon : ∀ n, IsConnected (points (lv z n)) := fun n => by
    rw [image_lv]; exact (hex.1 n).1.2.1.image _ (continuous_id.add continuous_const).continuousOn
  refine ae_all_iff.2 fun n => ?_
  have hz' : z ∈ points (lv z n) := by rw [mem_lv, add_neg_cancel]; exact (hex.1 n).1.1
  have hc := code_sample hgood hF (half_fits hb) hv hz' (hcon n) (hcon (n+1)) (hins (hex.1 n).2 _ _ (image_lv n) (image_lv (n+1)))
    (hins (hex.1 (n+1)).1.2.2 _ _ (image_lv (n+1)) hU)
  filter_upwards [hc, hrg] with h h1 h2
  exact reads_uniq (reads_geometry h2 n) h1

/-- The code of a field with another height. -/
theorem code_shift {W O : Window} (r : ℝ) (m : ℤ) (g : HField) (c c' : ℝ) (hr : r = c - c' - m * (Seed.flow k 0 0).r) (hO : O ≤ hWin) :
    codeO (.flow k 0 0) z c W O (restrictField O g) = codeO (.flow k 0 0) z c' W O (restrictField O (shift g r)) := by
  unfold codeO
  congr 2
  have h1 : moveField (around O z) z c (restrictField O g) = shift (moveField (around O z) z c' (restrictField O (shift g r))) (m * (Seed.flow k 0 0).r) := by
    rw [N29_12Fin.restrict_shift hO, N29_8Prop.moveField_shift N28_2Fin.around_maps]
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, N28_2Fin.moveField_apply N28_2Fin.around_maps, N28_2Fin.moveField_apply N28_2Fin.around_maps, hr]
    ring
  rw [h1, N28_4Fin.reduce_shift_int]

theorem lv_le (n : ℕ) (hex : Exhausts (around hWin z) (exhauster (around hWin z))) : lv z n ≤ hWin := fun w hw => by
  have h1 := (hex.1 n).1.2.2.2 (subset_closure (mem_lv.1 hw))
  have h2 := mem_around.1 h1
  rwa [neg_add_cancel_right] at h2

theorem rayStep : RayStep := fun k θ θ' b b' z m hk hb hb' hz hv => by
  intro S
  have hL : HasLawOn b.law S b'.law := law_move hk.1 hb hb' fun x h1 h2 => by linarith [hv x h1 h2]
  refine ⟨hL, ?_⟩
  have hcl : ∀ᵐ h ∂b'.law, Ray.closedAt hWin z (halfRay k θ' b' z h) (halfPath k θ' b' z h) := by
    filter_upwards [N43_2Fin.ae_fine_half (θ := θ') hk hb' hz, N43_2Fin.landStep N31_2Fin.n31_2 k θ' b' z hk hb' hz]
      with h hf ⟨q, hq, hq'⟩ using (N43_2Fin.closeStep z _ q hz hf hq hq').1
  have h2 := codes_ae (θ := θ') hk hb' hz
  rw [← hL.2] at hcl h2
  have hP := N43_2Fin.isProb_law hk hb
  have hgood := N26_1Fin.flow_good k hk
  have hrg := ae_rg_one hgood (half_fits hb) (N43_2Fin.version (θ := θ) hk hb hz).2
  filter_upwards [codes_ae (θ := θ) hk hb hz, ae_of_ae_map hL.1 h2, ae_of_ae_map hL.1 hcl, hrg] with h h1 h2 h3 h4
  have hr0 : (Seed.flow k 0 0).r = period k := N25_6Fin.flow_r hk.1
  have e : Ray.geometry hWin z (halfRay k θ b z h) = Ray.geometry hWin z (halfRay k θ' b' z (S h)) := funext fun n => by
    rw [h1 n, h2 n]
    exact code_shift _ m h _ _ (by rw [hr0]) (lv_le _ h4.ex)
  refine ⟨?_, h3⟩
  unfold halfPath Ray.limitPath
  rw [e]

end IGBlueprint.Lib.N63_7Fin
