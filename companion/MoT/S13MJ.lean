import MoT.S13MI
import MoT.S13MG
import MoT.S13O

/-!
# 13.M, part J: the statement for one chain with two rays

The ray `j` cuts the chain `r` into the side `τ` (lists `a`) and the side `τ.opp` (lists `e`); the ray `j'` runs in the pieces of `e`. The middle sector is
`walls 1`. `Cfg` collects what almost every chain has.
* `Cfg.back`, `Cfg.forth`: the seam of the middle sector and the seam of the cut at the ray `j` (clause 1 of 13.M).
* `inner_forth`, `inner_back`: the seam at the ray `j'` in the chain and in the pieces of `e` (clause 2 of 13.M).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S13M

open MoT.Anc MoT.Sk13 MoT.S13C0
open IGBlueprint.Lib.N5_3Fin (Good)

variable {γ : ℝ} {p q : RawChain (Dec hWin 1)} {r : RawChain (Dec hWin 2)} {j j' : _root_.Fin 2} {τ : Side}

/-- What is used of a chain cut by independent chords. -/
structure Inner (γ : ℝ) (q : RawChain (Dec hWin 1)) : Prop where
  chords : Chords q
  reads : ∀ F, IsCut γ q F → S13O.OuterReads γ q F

/-- With a length along the chord the outer lengths are the ambient ones. -/
theorem outerLen {F : Side → CutData} (H : S13O.OuterReads γ q F) {t : Side} (hF : Full γ (F τ).out t) : OuterLen γ q (F τ) τ where
  outer m l' g hg l h c e B hB hm := by
    rw [S13O.bankLen_eq (H.limit τ m l' g hg).1 (S13O.innerLimit_of_diffuse (hF m l' g hg) τ) hB hm]
    exact H.outer τ m l' g hg l h c e B hB hm
  contact i l h c e := (H.contact i l h c e).2

/-- Chords do not run in the real line, if contacts have no length. -/
theorem thin_of (hr : RegChain γ (forget p)) {F : Side → CutData} (H : S13O.OuterReads γ p F) : Thin p := fun i l h c e σ => by
  by_contra hne
  have h1 := (hr.length i l h (S13O.forget_some e)).1.diffuse.2 (interior ((c 0).realTrace ∩ σ.ray))
    ((interior_subset.trans inter_subset_right).trans (S13O.ray_subset σ)) isOpen_interior (nonempty_iff_ne_empty.2 hne)
  exact h1.ne' (measure_mono_null (interior_subset.trans inter_subset_left) (H.contact i l h c e).2)

theorem inner_forget {n : ℕ} (e : CutData) (r : RawChain (Dec hWin n)) (j : _root_.Fin n) : forget (Sk13.inner e r j) = e.out := by
  funext m
  show ((e.out m).map _).map _ = e.out m
  cases e.out m <;> rfl

theorem inner_labelled {n : ℕ} {e : CutData} {r : RawChain (Dec hWin n)} {j : _root_.Fin n} (h : Labelled e.out) : Labelled (Sk13.inner e r j) :=
  S13O.labelled_of_forget (by rwa [inner_forget])

/-- Every ray is a wall of the middle sector. -/
def Wall (j : _root_.Fin 2) (τ : Side) : Prop := ∀ c : _root_.Fin 2 → Curve, walls 1 c τ = c j

theorem wall_left : Wall 0 .left := fun c => by simp [walls, Side.select]
theorem wall_right : Wall 1 .right := fun c => by simp [walls, Side.select]

theorem of_runs {i : _root_.Fin 3} {d : CutData} (hd : d.Of γ half (walls i) r) {s : Side} {k : _root_.Fin 2} (hw : ∀ c, walls i c s = c k) {m : ℕ}
    (hm : (d.out m).isSome) : ∃ l h c, r (d.idx m) = some (l, h, c) ∧
      ∀ x > 0, (d.piece m).F (realPt (s.sign * x)) = (c k).run ((d.piece m).u s x) ∧ (d.piece m).u s x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, h, c, e, hp, -⟩ := hd.1 _ _ _ hg
  obtain ⟨-, h0, -, h1, -, -, hi, hf⟩ := hp.2 s
  refine ⟨l, h, c, e, fun x hx => ⟨by rw [← hw c]; exact hf x hx, ?_⟩⟩
  have h2 : (d.piece m).u s x ∈ Ioo ((d.piece m).a s) ((d.piece m).b s) := hi ▸ mem_image_of_mem _ hx
  exact ⟨h0.trans h2.1.le, h2.2.le.trans h1⟩

theorem along_of {i : _root_.Fin 3} {d : CutData} (hd : d.Of γ half (walls i) r) {s : Side} (hw : ∀ c, walls i c s = c j) : Along (keep j r) d s :=
  fun m hm => by
    obtain ⟨l, h, c, e, h1⟩ := of_runs hd hw hm
    exact ⟨l, h, fun _ => c j, by simp [keep, RawChain.map, e], h1⟩

theorem runs_of {i : _root_.Fin 3} {d : CutData} (hd : d.Of γ half (walls i) r) {s : Side} (hw : ∀ c, walls i c s = c j) :
    Runs (fun i => curveAt r i j) d s := fun m hm x hx => by
  obtain ⟨l, h, c, e, h1⟩ := of_runs hd hw hm
  have : curveAt r (d.idx m) j = c j := by simp [curveAt, e]
  simp only [this]; exact h1 x hx

/-- Every pair of lists of two neighbouring sectors is seen in the pieces of `e`. -/
def Nests (γ : ℝ) (r : RawChain (Dec hWin 2)) (e : CutData) (q : RawChain (Dec hWin 1)) (i₀ i₁ : _root_.Fin 3) : Prop :=
  ∀ d₀ d₁ : CutData, d₀.Of γ half (walls i₀) r → d₁.Of γ half (walls i₁) r →
    ∃ F, IsCut γ q F ∧ Nest e d₀ (F .left) ∧ Nest e d₁ (F .right)

/-- What almost every chain has, for the ray `j` with the middle sector on the side `τ.opp`. -/
structure Cfg (γ : ℝ) (r : RawChain (Dec hWin 2)) (j j' : _root_.Fin 2) (τ : Side) : Prop where
  labels : Labelled (keep j r)
  chords : Chords (keep j r)
  thin : Thin (keep j r)
  nest : ∀ e, Lists γ (keep j r) τ.opp e → ∀ d : CutData, d.Of γ half (walls 1) r → ∃ F, IsCut γ (Sk13.inner e r j') F ∧ Nest e d (F τ)
  good : ∃ e, Lists γ (keep j r) τ.opp e ∧ RegChain γ e.out ∧ Inner γ (Sk13.inner e r j')
  mid : ∃ d : CutData, d.Of γ half (walls 1) r

theorem Cfg.mid_seam (H : Cfg γ r j j' τ) (hw : Wall j τ) {a e d : CutData} (ha : Lists γ (keep j r) τ a) (he : Lists γ (keep j r) τ.opp e)
    (her : RegChain γ e.out) (hq : Inner γ (Sk13.inner e r j')) (hd : d.Of γ half (walls 1) r) (hF : Full γ d.out τ) :
    Seam γ a τ.opp e τ ↔ Seam γ a τ.opp d τ := by
  obtain ⟨F, h1, h2⟩ := H.nest e he d hd
  exact seam_iff H.labels H.chords H.thin ha he (along_of hd hw) h2 (h1 τ) (inner_labelled her.labels) hq.chords
    (outerLen (hq.reads F h1) (h2.out ▸ hF)) (inner_forget e r j') (Reg.full her τ) (Reg.fin her τ) hF

/-- **Clause 1, from the fan to the cut.** -/
theorem Cfg.back (H : Cfg γ r j j' τ) (hw : Wall j τ) {a e : CutData} (ha : Lists γ (keep j r) τ a) (he : Lists γ (keep j r) τ.opp e)
    (hS : ∀ d : CutData, d.Of γ half (walls 1) r → Seam γ a τ.opp d τ) : Seam γ a τ.opp e τ := by
  obtain ⟨e₀, h1, h2, h3⟩ := H.good
  obtain ⟨d, hd⟩ := H.mid
  exact Seam.indep H.chords he h1 h2 ((H.mid_seam hw ha h1 h2 h3 hd (hS d hd).2.2).2 (hS d hd))

/-- **Clause 1, from the cut to the fan.** -/
theorem Cfg.forth (H : Cfg γ r j j' τ) (hw : Wall j τ) {a d : CutData} (ha : Lists γ (keep j r) τ a) (hd : d.Of γ half (walls 1) r)
    (hr : RegChain γ d.out) (hS : ∀ e, Lists γ (keep j r) τ.opp e → Seam γ a τ.opp e τ) : Seam γ a τ.opp d τ := by
  obtain ⟨e₀, h1, h2, h3⟩ := H.good
  exact (H.mid_seam hw ha h1 h2 h3 hd (Reg.full hr τ)).1 (hS e₀ h1)

/-! ## The ray in the pieces -/

variable {e : CutData} {i₀ i₁ : _root_.Fin 3} {σ : Side}

/-- **Clause 2, from the pieces to the chain.** -/
theorem inner_forth (hG : Chords (keep j r)) (he : Lists γ (keep j r) σ e) (hN : Nests γ r e (Sk13.inner e r j') i₀ i₁)
    (hq : Chords (Sk13.inner e r j')) (hC : ∀ i, (r i).isSome → (curveAt r i j').Simple) (h0 : ∀ c, walls i₀ c .right = c j')
    (h1 : ∀ c, walls i₁ c .left = c j') (hS : ∀ F, IsCut γ (Sk13.inner e r j') F → SeamOK γ (F .left) (F .right)) {d₀ d₁ : CutData}
    (hd₀ : d₀.Of γ half (walls i₀) r) (hd₁ : d₁.Of γ half (walls i₁) r) : SeamOK γ d₀ d₁ := by
  obtain ⟨F, hF, n0, n1⟩ := hN d₀ d₁ hd₀ hd₁
  have hC' : ∀ i, (keep j r i).isSome → (curveAt r i j').Simple := fun i h => hC i (by simpa [keep, RawChain.map] using h)
  exact (inner_iff (s := .left) hG he (inner_forget e r j') hq hC' (hF .left) (hF .right) n0 n1 (runs_of hd₀ h0) (runs_of hd₁ h1)).1 (hS F hF)

/-- **Clause 2, from the chain to the pieces.** -/
theorem inner_back (hG : Chords (keep j r)) (he : Lists γ (keep j r) σ e) (hN : Nests γ r e (Sk13.inner e r j') i₀ i₁)
    (hq : Chords (Sk13.inner e r j')) (hC : ∀ i, (r i).isSome → (curveAt r i j').Simple) (h0 : ∀ c, walls i₀ c .right = c j')
    (h1 : ∀ c, walls i₁ c .left = c j') (hx : ∀ i, ∃ d : CutData, d.Of γ half (walls i) r)
    (hS : ∀ d₀ d₁ : CutData, d₀.Of γ half (walls i₀) r → d₁.Of γ half (walls i₁) r → SeamOK γ d₀ d₁)
    {F : Side → CutData} (hF : IsCut γ (Sk13.inner e r j') F) : SeamOK γ (F .left) (F .right) := by
  obtain ⟨b₀, hb₀⟩ := hx i₀
  obtain ⟨b₁, hb₁⟩ := hx i₁
  obtain ⟨B, hB, n0, n1⟩ := hN b₀ b₁ hb₀ hb₁
  obtain ⟨d₀, hd₀, m0⟩ := renest he hb₀ n0 (hB .left) (hF .left) hq (inner_forget e r j')
  obtain ⟨d₁, hd₁, m1⟩ := renest he hb₁ n1 (hB .right) (hF .right) hq (inner_forget e r j')
  have hC' : ∀ i, (keep j r i).isSome → (curveAt r i j').Simple := fun i h => hC i (by simpa [keep, RawChain.map] using h)
  exact (inner_iff (s := .left) hG he (inner_forget e r j') hq hC' (hF .left) (hF .right) m0 m1 (runs_of hd₀ h0) (runs_of hd₁ h1)).2 (hS d₀ d₁ hd₀ hd₁)

end MoT.S13M
