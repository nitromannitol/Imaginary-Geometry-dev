import IGBlueprint.Lib.N78_MzbLst
import IGBlueprint.Lib.N78_MzbArg
import IGBlueprint.Lib.N78_MzbWrd
import IGBlueprint.Lib.N78_MzbMrk
import IGBlueprint.Lib.N78_MypTrn
import IGBlueprint.Lib.N77_3FinFac

/-!
# Node 78.1, `HeadWordStep`: the marks of the last chamber and of the head

`some_core`: the first path moves and is stopped. Off finitely many points the word of the last chamber at `t` has the height of the word of the head at `b t`, where `b` is the
boundary map between the two charts; and where the chart of the chamber is real around `t`, the argument of the head chart vanishes at `b t`. `adj_heights` is the case without a stop.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mzb
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N78_Mxw (headArg)
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N14_1FinTrcFwd (img img_real)
open IGBlueprint.Lib.N78_Myp (Tr)
open IGBlueprint.Lib.N78_Myp.Pic (Z)

attribute [-instance] IGBlueprint.curveTopology

theorem ray_of {x : ℝ} (h : x ≠ 0) : ∃ σ : Side, x ∈ σ.ray := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨.left, by show 0 < Side.left.sign * x; simp only [Side.sign]; linarith⟩
  · exact ⟨.right, by show 0 < Side.right.sign * x; simp only [Side.sign]; linarith⟩

theorem mem_breaks {w : Word} {σ : Side} {m ρ : ℝ} (h : w.atSide σ = [(m, ρ)]) : m ∈ w.breaks := by
  cases σ
  · have h : w.left = [(m, ρ)] := h
    simp [Word.breaks, h]
  · have h : w.right = [(m, ρ)] := h
    simp [Word.breaks, h]

theorem zero_breaks (w : Word) : (0 : ℝ) ∈ w.breaks := Finset.mem_insert_self _ _

/-- The boundary map keeps the sides. -/
theorem tr_ray {E : Set Sph} {f₁ f : SphereMap} {φ : ℂ → ℂ} {b : ℝ → ℝ} (T : Tr E f₁ f φ b) {σ : Side} {t : ℝ} (ht : t ∈ Z E f) (hs : t ∈ σ.ray) :
    b t ∈ σ.ray := by
  have hs : 0 < σ.sign * t := hs
  show 0 < σ.sign * b t
  cases σ <;> simp only [Side.sign] at hs ⊢
  · have := T.mono ht T.z (show t < 0 by linarith)
    rw [T.b0] at this; linarith
  · have := T.mono T.z ht (show 0 < t by linarith)
    rw [T.b0] at this; linarith

/-- Without a stop: a word with both marks at 0. -/
theorem adj_heights {l r q : ℝ} (hw : (Word.adjacent l r).ordered) {σ : Side} {t s : ℝ} (ht : t ∈ σ.ray) (hs : s ∈ σ.ray) :
    (Word.adjacent l r).heights q t = (Word.adjacent l r).heights q s := by
  have ne : ∀ {x : ℝ}, x ∈ σ.ray → x ≠ 0 := fun {x} hx h => by
    have hx : 0 < σ.sign * x := hx
    rw [h, mul_zero] at hx; exact lt_irrefl _ hx
  have nb : ∀ {x : ℝ}, x ∈ σ.ray → x ∉ (Word.adjacent l r).breaks := fun {x} hx h => by
    have : x = 0 := by simpa [Word.breaks, Word.adjacent] using h
    exact ne hx this
  have e : (Word.adjacent l r).atSide σ = [(0, σ.select l r)] := by cases σ <;> rfl
  rw [single_heights hw e (by simp) ht (nb ht) (ne ht), single_heights hw e (by simp) hs (nb hs) (ne hs), mul_zero, ite_eq_left (show 0 < σ.sign * t from ht),
    ite_eq_left (show 0 < σ.sign * s from hs)]

theorem swap_left (p : PairParameters) : p.swap.left = p.right := by
  simp only [PairParameters.left, PairParameters.right, PairParameters.swap]; ring

theorem swap_right (p : PairParameters) : p.swap.right = p.left := by
  simp only [PairParameters.left, PairParameters.right, PairParameters.swap]

/-- **The first path moves and is stopped.** -/
theorem some_core {p : PairParameters} {q s : ℝ} {a : Stage} {T : ℝ≥0} (hG : a ∈ GoodSt) (hm : a ∈ wordM p.swap.word) (hc : N78_Myq.Cut p.swap.word a T)
    (S : PrefixStop) {x : DirectedPair} {l : Lens} {X : Curve} (T2 : Two x l X) (hyX : (a.segment T).trace ⊆ X.trace) {I : AnnularCut} {A B : Curve} {D : Chamber}
    (hI : I.marked) (hsm : I.stubMark) (hlf : orderedLifts (liftA x) (liftB x) x) (hst : I.stub = orderedPrefix x.1 s) (o : I.ordered (B, A))
    (hl2 : logCrossing I true x.2 A) (hD : D ∈ I.disks A false) (he : D.enter = I.start false) {F : SphereMap} {V E : Set Sph} (hF : Extended F half V)
    (hV : V ⊆ half) (same : ∀ z ∈ closure half, look l (F z) = I.logPoint (value (D.chart z))) (edge : ∀ z ∈ closure half, F z ∈ E ↔ D.chart z ∈ I.oneEdge)
    (hpE : pole ∈ E) {φ : ℂ → ℂ} {b : ℝ → ℝ} (Tr₁ : Tr E (segChart (a.segment T)) F φ b) (hw₁ : (segWord p.swap.word (a.segment T)).ordered)
    (hwI : (I.word p false A D).ordered) {t : ℝ} (ht : t ∈ Z E F) (h0 : t ≠ 0) (hb : t ∉ (I.word p false A D).breaks)
    (hb₁ : b t ∉ (segWord p.swap.word (a.segment T)).breaks) :
    (I.word p false A D).heights q t = (segWord p.swap.word (a.segment T)).heights q (b t) ∧
      ((∀ᶠ u : ℝ in 𝓝 t, (localCoord F u).im = 0) → Tendsto (headArg (some S) (a.segment T)) (𝓝[H] (b t : ℂ)) (𝓝 0)) := by
  have hT := hc.pos
  obtain ⟨σ, hσ⟩ := ray_of h0
  obtain ⟨r, hr, hr1, hr2, hr3⟩ := last_real hI o hD he σ
  have a1 := word_side (p := p) hD.2.1 he hr1
  have a2 : (segWord p.swap.word (a.segment T)).atSide σ = [(img a T σ 0, σ.select p.swap.left p.swap.right)] := seg_side hG hm hT σ
  have hFm : MapsTo F (closure half) (closure half) := fun z hz => closure_mono hV (N78_Myp.img_cl hF hz)
  have hbσ := tr_ray Tr₁ ht hσ
  have val : ∀ u ∈ Z E F, F (realPt u) = a.zipChart T (realPt (b u)) := fun u hu =>
    (Tr₁.trb u hu).symm.trans (hc.chart (N9_8.realPt_mem_closure_half _))
  have key := T2.mark_side hF.2 hFm (fun α β hαβ c => N77_3Fin.Sup.ext_const hF hαβ c) (σ := σ) (r := r) (m := img a T σ 0) (b := b) Tr₁.ed.op Tr₁.cont
    (fun u _ hu hlt => by
      obtain ⟨y, hy⟩ := hr2 u hu hlt
      rw [same _ (N9_8.realPt_mem_closure_half u), hy]
      exact inner_read hlf hst hsm y)
    (fun u hZ hu hlt => by
      obtain ⟨z, hz, k, hk⟩ := hr3 u hu hlt fun h => hZ ((edge _ (N9_8.realPt_mem_closure_half u)).2 h)
      rw [same _ (N9_8.realPt_mem_closure_half u), hz]
      exact copy_read hI o hl2 hk)
    (fun u hZ hu hlt => by
      rw [val u hZ]
      exact hyX (N78_Myn.zip_in hG hT (tr_ray Tr₁ hZ hu) hlt))
    (fun u hZ _ hlt => by
      rw [val u hZ]
      exact N78_Myn.zip_out hG hT hlt)
    ht hσ (fun h => hb (h ▸ mem_breaks a1)) (fun h => hb₁ (h ▸ mem_breaks a2))
  refine ⟨?_, fun hre => arg_free hc hG S (σ := σ) (key.2 ?_)⟩
  · rw [single_heights hwI a1 (le_of_lt hr) hσ hb fun h => hb (h ▸ mem_breaks a1),
      single_heights hw₁ a2 (img_real hG hT σ (by simp)).2 hbσ hb₁ fun h => hb₁ (h ▸ mem_breaks a2), swap_left, swap_right]
    simp only [key.1]
  · filter_upwards [hre, Tr₁.ed.op.mem_nhds ht] with u hu hZ
    have h1 : F (realPt u) ≠ pole := fun h => hZ (show F (realPt u) ∈ E from h ▸ hpE)
    refine ⟨(localCoord F u).re, ?_⟩
    have h2 : pt (localCoord F u) = F (realPt u) := N14_2Fin.pt_value_eq h1
    rw [← h2]
    exact congrArg pt (Complex.ext (by simp) (by simpa using hu))

end IGBlueprint.Lib.N78_Mzb
