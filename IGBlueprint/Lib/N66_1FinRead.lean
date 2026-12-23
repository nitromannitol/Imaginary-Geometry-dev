import IGBlueprint.Lib.N66_1FinRMix
import IGBlueprint.Lib.N66_1FinRSix
import IGBlueprint.Lib.N66_1FinCelEnd
import IGBlueprint.Lib.N65_4FinJ2
import IGBlueprint.Lib.N65_4FinPAsm

/-!
# Node 66.1: `ReadStep`, the heights in the valid cells

`Cel.line`: the value at a genuine point, from the values of the outward field. `readStep_of`: the step, from 35.3, 47.2, the first clause of 50.2, 63.7 (`N66_3Fin.Inp`) and 65.1 (strong form).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (Arc0)
open IGBlueprint.Lib.N62_8Fin

variable {Z : BankPair} {X : Curve} {C : Chamber} {d : RoundCell} {u : ℂ} {s : Side} {x K : ℝ} {φ : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {ω : HField}

/-- **The value at a genuine point** which goes to the point `y`. -/
theorem Cel.line (c : Cel Z X C d u) (hK : 4 < K) {w : Word} (hw : w.branching K) (Q : Clk Z d s φ) (hS : Sec Z d s a) (B : Bnk u (Z s) a) {g : HField} {S : Set Sample} {P : Curve} {ρ : ℝ → ℝ}
    (E : Edg K w u g S s P (fun v => d.f (realPt (s.sign * v))) ρ) (hx : x ∈ s.ray) (hg : x ∈ (d.projected u).genuine u) {y : ℝ} (hy : coverOut u (d.f (realPt x)) = realPt y)
    (hyc : y ∉ (w.outerSteps K).changes)
    (hb : ∀ (I : Set ℝ) (v : ℝ), Disjoint I ((w.outerSteps K).changes : Set ℝ) → (∀ t ∈ I, (w.outerSteps K).value t = v) → boundaryValue ω I v) :
    ∃ r > 0, boundaryValue (coordField hWin (gc d u) (d.projected u).arg (chi (dual K)) ω) (Ioo (x - r) (x + r)) ((w.outerSteps K).value y) := by
  -- the lap
  have hr : ∀ᶠ z in 𝓝 x, ∃ p : ℝ, d.f (realPt z) = realPt p ∧ InLap s 0 p := by
    have hgo : IsOpen ((d.projected u).genuine u) := isOpen_interior
    filter_upwards [hgo.mem_nhds hg, (ray_open s).mem_nhds hx] with z hz hzs
    have hz0 : 0 < s.sign * z := hzs
    have h1 := (c.genuine_iff Q hzs).1 hz
    have h3 : ∀ᶠ r in 𝓝 (s.sign * z), Rl u (fun v => d.f (realPt (s.sign * v))) r := by
      exact (sgn_tend s z).eventually h1
    obtain ⟨p, -, hp⟩ := E.real c.hu hz0 h3.self_of_nhds
    have h5 := (E.inside hK hw hz0 h3 h3.self_of_nhds.eq).1
    rw [hp, lapOf_real] at h5
    refine ⟨p, ?_, ?_⟩
    · have : d.f (realPt (s.sign * (s.sign * z))) = realPt p := hp
      rwa [sgn_sq] at this
    · show s.sign * coverLap p ∈ Ioo (-(((0 : ℕ) : ℝ) + 1)) (-((0 : ℕ) : ℝ))
      simpa using h5
  -- the piece of the line
  have h1 : ∀ᶠ t in 𝓝 y, (w.outerSteps K).value t = (w.outerSteps K).value y := N47_2FinLaw.outer_valid K w y hyc
  have h2 : ∀ᶠ t in 𝓝 y, t ∉ ((w.outerSteps K).changes : Set ℝ) := ((w.outerSteps K).changes.finite_toSet.isClosed.isOpen_compl).mem_nhds hyc
  obtain ⟨J, hJs, hJo, hyJ⟩ := _root_.mem_nhds_iff.1 (h1.and h2)
  refine c.gen Q hS B hx hr hJo (hb J _ (disjoint_left.2 fun t ht => (hJs ht).2) fun t ht => (hJs ht).1) ?_
  rw [hy]; exact hyJ

/-- **Node 66.1, the heights in the valid cells.** -/
theorem readStep_of (hi : N66_3Fin.Inp) (hS : N65_1Fin.Strong) : ReadStep := by
  intro hI K w u hK hw hu
  obtain ⟨S, hSc, hSl⟩ := exists_leave (N47_2Fin.dual_flowing hK.1)
  filter_upwards [N65_4Fin.lapRule'_of hi hS K hK S hSc w hw u hu, hi.h645 K w u hK hw hu, N65_3Fin.rootStep hi.h35 hi.h57 K w u hK hw hu, ae_six hi hS hI hK hw hu,
    ae_con hi hS hK hw hu, N65_4Fin.out_ae w (N63_1Fin.bv_ae (N47_2FinLaw.outer_valid K w))] with g hl hg hR h6 h7 hb hp C hC d hd
  have hocc := hp.2.2.2.2
  obtain ⟨-, -, -, -, ⟨hord, -, -, hhalf⟩, -⟩ := hp
  obtain ⟨hfit, -, ⟨hT, hA, hsec⟩, hinh, hL⟩ := hd
  have hbank := N65_4Fin.joined_bank (d := fusedAt K w g u) hu hg hR
  have harc : ∀ s, Arc0 (joined (fusedAt K w g u) s) := fun s => by
    obtain ⟨b1, b2, b3, b4, -⟩ := hbank s
    exact ⟨b1, b2, b4, fun t ht e => ht.2.ne (b1 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans b3.symm))⟩
  have G : N50_2Fin.Gst (joined (fusedAt K w g u)) _ C d.f := ⟨hord, harc, fun s => (hbank s).2.2.1, hC, hhalf C hC, hfit⟩
  have c : Cel (joined (fusedAt K w g u)) _ C d u := ⟨hu, hocc, hC, G, hT, hA, hL, fun s t ht => (hl s t ht).1⟩
  obtain ⟨hbv, -, -, -, hgen, hoff, -⟩ := hinh
  choose φ Q using fun s => cell_clk G s
  choose a hst hrel using hsec
  choose ρ E using fun s => edg_of (g := g) (K := K) (w := w) hu (S := S) hSl G s (N65_4Fin.out_joined (d := fusedAt K w g u) hu hg hR s) (hl s)
  have hside : ∀ s : Side, ∃ F : Set ℝ, F.Countable ∧ ∀ x ∈ s.ray, x ∉ F → x ∉ (d.projected u).genuine u →
      ∃ r > 0, boundaryValue (outF d K u g) (Ioo (x - r) (x + r)) (-s.sign * lam K) := fun s => by
    obtain ⟨B, hB, hO⟩ := h7 s (a s) (h6 s (a s) (hst s)).1
    exact c.side hK.1 (Q s) (hrel s) (h6 s (a s) (hst s)).2 hB hO
  choose F hF hval using hside
  refine heights_of (b := d.b) (E := ⋃ s, F s) hbv (countable_iUnion hF) fun x hxF hx0 hxc => ?_
  obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or hx0
  have hs' : x ∈ s.ray := hs
  by_cases hg : x ∈ (d.projected u).genuine u
  · obtain ⟨y, hy⟩ := ((c.genuine_iff (Q s) hs').1 hg).self_of_nhds
    obtain ⟨h1, h2⟩ := hgen x hg y hy.symm
    rw [show d.b.value x = (w.outerSteps K).value y from h2 hxc]
    exact c.line hK.1 hw (Q s) (hrel s) (h6 s (a s) (hst s)).1 (E s) hs' hg hy.symm (fun h => hxc (h1 h)) hb
  · rw [show d.b.value x = -s.sign * lam K from (hoff s x hs' hxc hg).1]
    exact hval s x hs' (fun h => hxF (mem_iUnion.2 ⟨s, h⟩)) hg

end IGBlueprint.Lib.N66_1Fin
