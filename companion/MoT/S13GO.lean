import MoT.S13GDef
import MoT.S13GM

/-!
# 13.G, part O: the sector on the side `s` of one ray, cut by the other ray, is a configuration of 12.2

`inner_conf` (deterministic) and `inner_ae` (almost every chain with two rays). `j` is the ray which bounds the sector, `j'` the ray inside, `i σ` the
numbers of the two small sectors.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good shore)
open scoped ENNReal

namespace MoT.S13G

open MoT.Anc MoT.S13C0 MoT.Sk13

variable {γ x y z : ℝ} {h : HField} {c : Fin 2 → Curve} {s : Side} {p : Piece} {D f : Side → CutData} {R : Measure ℂ → HField}

theorem keep_single (j : Fin 2) : keep j (RawChain.single (h, c)) = RawChain.single (h, fun _ : Fin 1 => c j) := by
  funext i
  by_cases hi : i = 0
  · subst hi; rfl
  · simp [keep, RawChain.map, RawChain.single, hi]

theorem run_of {d : CutData} {i : Fin 3} {τ : Side} {a : Curve} (hd : d.Of γ half (walls i) (RawChain.single (h, c))) (hw : walls i c τ = a)
    (m : ℕ) (hm : (d.out m).isSome) : d.idx m = 0 ∧ ∃ t t', RunsAlong (d.piece m).F τ a t t' ((d.piece m).u τ) := by
  obtain ⟨⟨l, g⟩, e⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l', h', c', e1, hp, -⟩ := hd.1 m l g e
  obtain ⟨h0, e2⟩ := single_eq e1
  obtain ⟨-, rfl⟩ := Prod.mk.inj e2
  exact ⟨h0, _, _, hw ▸ (hp.2 τ).2⟩

/-- **One bead.** -/
theorem inner_conf {j j' : Fin 2} (hc : Good (c j)) (hy : Pasted (c j) (c j') s) (hp : Pc (c j) s p) (hone : ∀ p', Pc (c j) s p' → p'.U = p.U)
    (hf : NestedCut γ (oneList γ h p) (Sk13.inner (oneList γ h p) (RawChain.single (h, c)) j') D f) (hT : ∀ σ, Tame γ (D σ).out)
    (hD : ∀ σ m, ((D σ).out m).isSome → (D σ).idx m = 0 ∧ ∃ t t', RunsAlong ((D σ).piece m).F σ.opp (c j') t t' (((D σ).piece m).u σ.opp))
    (hM : Matched γ (D .left) .right (D .right) .left) (hr : Ray1 γ h (c j')) (hA : AreaReadings γ h)
    (recover : ∀ t : ℝ, 0 < t → R (qArea γ (chg γ hWin (mulChart t) (fld γ h p))) = chg γ hWin (mulChart t) (fld γ h p)) :
    ∃ w : Weld, Weldable γ R w ∧ w.sides γ = (plainBeads γ (D .left).out, plainBeads γ (D .right).out) ∧
      sector γ (sideOf s) (keep j (RawChain.single (h, c))) = plainBeads γ (RawChain.single w.h) := by
  rw [inner_one] at hf
  obtain ⟨ray, seam, hw⟩ := inner_weld hc hy hp hf hT hD hM (hr.dense s) hA hr.null recover
  refine ⟨_, hw, ?_, ?_⟩
  · rw [(weld_chain hw).2.1 f hf.cut, hf.out, hf.out]
  · rw [keep_single]
    exact (sector_chain (labelled_single _) (sideOf s) fun n l h' c' e => by
      obtain ⟨-, e2⟩ := single_eq e
      obtain ⟨-, rfl⟩ := Prod.mk.inj e2
      exact goodWalls_chord (c := fun _ => c j) hc.1 (S13C1.outwards hc) _).2 _ (oneList_of hp hone)

/-- **Almost every chain with two rays.** -/
theorem inner_ae (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hT : γ ^ 2 / 2 ≤ x + y + z) {j j' : Fin 2} {i : Side → Fin 3}
    (hP : ∀ c, S13S1.TwoRays c → Pasted (c j) (c j') s) (hw : ∀ (c : Fin 2 → Curve) (σ : Side), walls (i σ) c σ.opp = c j')
    (hk : γ ^ 2 / 2 ≤ wt ![x, y, z] j s)
    (hN : ∀ᵐ r ∂fan3 γ x y z (rawWedge γ (x + y + z)), ∀ d : Fin 3 → CutData, (∀ i, (d i).Of γ half (walls i) r) →
      ∀ e : CutData, e.Of γ half (walls (sideOf s)) (keep j r) → ∃ f, NestedCut γ e (Sk13.inner e r j') (fun σ => d (i σ)) f)
    (hs : ∀ᵐ r ∂fan3 γ x y z (rawWedge γ (x + y + z)), ∀ d : Fin 3 → CutData, (∀ i, (d i).Of γ half (walls i) r) →
      Matched γ (d (i .left)) .right (d (i .right)) .left)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hS : HasLawOn (fan3 γ x y z (rawWedge γ (x + y + z))) (fun r => (sector γ (i .left) r, sector γ (i .right) r))
      ((auxLaw γ a).prod (auxLaw γ b))) (hR : Rule γ R) :
    ∀ᵐ r ∂fan3 γ x y z (rawWedge γ (x + y + z)), ∃ w : Weld, Weldable γ R w ∧ w.sides γ = (sector γ (i .left) r, sector γ (i .right) r) ∧
      sector γ (sideOf s) (keep j r) = plainBeads γ (RawChain.single w.h) := by
  have hv := S13S2.pos3 hx hy hz
  have := (SRO4.fanLaw_spec hγ _ hv).2.1
  have h1 := one_bead (γ := γ) hT (bead_facts hγ hR.1 hR.2 hT hv)
  have h2 := S13S1.ae_beads hγ hv (ρ := rawWedge γ (x + y + z)) (S13S1.ae_twoRays hγ _ hv)
  filter_upwards [h1, h2, hN, hs, tame_sides hγ ha hb hS] with r ⟨h, c, e, b1, _, b3, b4⟩ h2 h3 h4 ⟨r1, r2, t1, t2, ht⟩
  subst e
  have sec : ∀ i, (∃ d : CutData, d.Of γ half (walls i) (RawChain.single (h, c))) ∧ ∀ d : CutData, d.Of γ half (walls i) (RawChain.single (h, c)) →
      sector γ i (RawChain.single (h, c)) = plainBeads γ d.out := fun i =>
    sector_chain (labelled_single _) i fun n l h' c' e => by
      obtain ⟨-, e2⟩ := single_eq e
      obtain ⟨-, rfl⟩ := Prod.mk.inj e2
      exact b3 i
  choose d hd using fun i => (sec i).1
  have hs' := fun i => (sec i).2 _ (hd i)
  obtain ⟨⟨p, hp, hone⟩, hrec⟩ := (b4 j).2 s hk
  have hg := (b4 j).1.good
  obtain ⟨f, hf⟩ := h3 d hd (oneList γ h p) (by rw [keep_single]; exact oneList_of hp hone)
  have k0 := (Prod.mk.inj ht).1
  have k1 := (Prod.mk.inj ht).2
  obtain ⟨w, w1, w2, w3⟩ := inner_conf (R := R) hg (hP c (h2 0 0 h c rfl)) hp hone hf
    (fun σ => by
      cases σ
      · exact t1.congr (k0.symm.trans (hs' _))
      · exact t2.congr (k1.symm.trans (hs' _)))
    (fun σ m hm => run_of (hd (i σ)) (hw c σ) m hm) (h4 d hd) (b4 j').1 b1.1 (hrec p hp)
  exact ⟨w, w1, by rw [w2, hs', hs'], w3⟩

end MoT.S13G
