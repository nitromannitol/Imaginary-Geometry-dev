import IGBlueprint.Lib.N11_4GeoKeep

/-!
# Node 11.4: the labels of one configuration keep apart

`apart_of_tight`: the clauses of `Models` and `Central` which speak of several labels. From the draft
`N11_4SchemeRoot` of the other group.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Geo
open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA

theorem apart_of_tight (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∀ᶠ L : ℝ in atTop, ∀ (e : End) (T : BandTests), T.valid p e 40 L (fun i => gates i * L) →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ (d : Data) (δ : ℝ), 0 < δ → Geom d p e L δ → d.Tight ρ p e L →
        let A := d.labels (d.Realized p e L T)
        Separated A p e L ∧
        (∀ i h j a b, A.fits i h j a b → ∀ s, e.wallValue (p.wall s) ≠ 0 →
          let t := ((max a b : ℕ) : ℝ) * L
          Clear e (a * L) t (a * L + 7 * L) (A.mid i).broad (A.edge h s).broad ∧
          Clear e (a * L) t (t + 11 * L) (A.mid i).longer (A.edge h s).broad ∧
          ∀ s', s' ≠ s → e.wallValue (p.wall s') ≠ 0 →
            Clear e t t (t + 11 * L) (A.edge h s).broad (A.edge h s').broad) ∧
        ∃ σ : ℝ, 0 < σ ∧
          (∀ i h j a b, A.fits i h j a b → ∀ s, e.wallValue (p.wall s) ≠ 0 →
            ∀ x ∈ d.midK i, ∀ y ∈ d.edgeK h s,
            let m := (a : ℝ) * L - ((max a b : ℕ) : ℝ) * L
            separation (inBand (20 * L) (movedTo e m x)) (inBand (20 * L) y) σ ∧
            OffTube e 0 (A.edge h s).broad 0 (movedTo e m x) ∧
            OffTube e m (A.mid i).broad 0 y ∧ OffTube e m (A.mid i).longer 0 y ∧
            Disjoint (movedTo e m x).trace (boxAt e 0 (A.edge h s).B) ∧
            Disjoint y.trace (boxAt e m (A.mid i).B)) ∧
          ∀ i h j a b, A.fits i h j a b → ∀ s s', s ≠ s' →
            e.wallValue (p.wall s) ≠ 0 → e.wallValue (p.wall s') ≠ 0 →
            ∀ y ∈ d.edgeK h s, ∀ y' ∈ d.edgeK h s',
            separation (inBand (20 * L) y) (inBand (20 * L) y') σ ∧
            OffTube e 0 (A.edge h s').broad 0 y ∧ Disjoint y.trace (boxAt e 0 (A.edge h s').B) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL1
  intro e T hT
  have hL : 0 < L := by linarith
  have hμ : 0 < T.margin := hT.1
  set ρ : ℝ := min T.margin 1 / 16 with hρ
  have hρ0 : 0 < ρ := div_pos (lt_min hμ one_pos) (by norm_num)
  have hρ1 : ρ ≤ 1 / 16 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hρ2 : ρ ≤ T.margin / 16 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  refine ⟨ρ, hρ0, ?_⟩
  intro d δ _ hg ht A
  have level : ∀ D o k : ℝ, 0 ≤ o → o ≤ L → 0 ≤ k → k ≤ L →
      |e.sign * (D + o) - e.sign * (D + k)| + 30 * L + 1 ≤ 40 * L :=
    fun D o k h1 h2 h3 h4 => level_near h1 h2 h3 h4 hL1
  have cfg := fun i h j a b (hf : A.fits i h j a b) =>
    config (d := d) hT hL hρ0 hρ1 hρ2 hg.narrower hf
  refine ⟨?_, ?_, ρ / 2, by positivity, ?_, ?_⟩
  · -- the boxes and the tubes
    intro i h j a b hf s hs
    obtain ⟨D, u, v, c, ⟨a0, at', b0, bt, t1⟩, ⟨Ui, -⟩, ⟨Uj, -⟩, Uc, -, -, -, Suc, Svc, Scc⟩ :=
      cfg i h j a b hf
    have aL := at'.trans t1
    have bL := bt.trans t1
    have t0 := a0.trans at'
    obtain ⟨-, Ai, Ti⟩ := held (ht.mid i) Ui
    obtain ⟨-, Aj, Tj⟩ := held (ht.mid j) Uj
    have E := fun s hs => held (ht.edge h s hs) (Uc s hs)
    obtain ⟨-, Ae, Te⟩ := E s hs
    have be := (hg.edgeBasic h s hs).2.1
    refine ⟨?_, ?_, fun s' hs' hw'' => ?_⟩
    · exact apart_pair (Suc s) hL (level D _ _ a0 aL a0 aL) (level D _ _ t0 t1 a0 aL)
        (by linarith) (by linarith) Ai Ae (Ti _ rfl) (Te _ rfl)
        (hg.midBasic i).2.1 be (le_refl 8) (by norm_num : (8 : ℝ) ≤ 12) (hg.midEnd i).1
        (hg.edgeEnd h s hs)
    · exact apart_pair (Svc s) hL (level D _ _ b0 bL b0 bL) (level D _ _ t0 t1 b0 bL)
        (by linarith) (by linarith) Aj Ae (Tj _ rfl) (Te _ rfl)
        (hg.midBasic j).2.1 be (le_refl 8) (by norm_num : (8 : ℝ) ≤ 12) (hg.midEnd j).1
        (hg.edgeEnd h s hs)
    · obtain ⟨-, Ae', Te'⟩ := E s' hw''
      exact apart_pair (Scc s s' (Ne.symm hs')) hL (level D _ _ t0 t1 a0 aL)
        (level D _ _ t0 t1 a0 aL) (by linarith) (by linarith) Ae Ae' (Te _ rfl) (Te' _ rfl)
        be (hg.edgeBasic h s' hw'').2.1 (by norm_num : (8 : ℝ) ≤ 12) (by norm_num : (8 : ℝ) ≤ 12)
        (hg.edgeEnd h s hs) (hg.edgeEnd h s' hw'')
  · -- the clear patches
    intro i h j a b hf s hs
    obtain ⟨D, u, v, c, ⟨a0, at', -, -, t1⟩, ⟨Ui, Ui2⟩, -, Uc, -, -, -, Suc, -, Scc⟩ :=
      cfg i h j a b hf
    have aL := at'.trans t1
    have t0 := a0.trans at'
    obtain ⟨-, -, Ti⟩ := held (ht.mid i) Ui
    have E := fun s hs => held (ht.edge h s hs) (Uc s hs)
    obtain ⟨-, -, Te⟩ := E s hs
    refine ⟨?_, ?_, fun s' hs' hw'' => ?_⟩
    · exact clear_pair (Suc s) (level D _ _ a0 aL a0 aL) (level D _ _ t0 t1 a0 aL)
        (Ti _ rfl) (Te _ rfl)
    · exact clear_pair (Suc s) (level D _ _ a0 aL a0 aL) (level D _ _ t0 t1 a0 aL)
        (held_long (ht.long i) Ui Ui2) (Te _ rfl)
    · obtain ⟨-, -, Te'⟩ := E s' hw''
      exact clear_pair (Scc s s' (Ne.symm hs')) (level D _ _ t0 t1 a0 aL)
        (level D _ _ t0 t1 a0 aL) (Te _ rfl) (Te' _ rfl)
  · -- a middle and a shield
    intro i h j a b hf s hs x hx y hy m
    obtain ⟨D, u, v, c, ⟨a0, at', -, -, t1⟩, ⟨Ui, Ui2⟩, -, Uc, -, -, -, Suc, -, -⟩ :=
      cfg i h j a b hf
    have aL := at'.trans t1
    have t0 := a0.trans at'
    obtain ⟨Ki, Ai, Ti⟩ := held (ht.mid i) Ui
    obtain ⟨Ke, Ae, Te⟩ := held (ht.edge h s hs) (Uc s hs)
    set t : ℝ := ((max a b : ℕ) : ℝ) * L with htm
    have K := Suc s
    have r := level D _ _ a0 aL a0 aL
    have r' := level D _ _ t0 t1 a0 aL
    have fr : e.sign * (D + t) + e.sign * m = e.sign * (D + a * L) := by
      show e.sign * (D + t) + e.sign * ((a : ℝ) * L - t) = _
      ring
    have f0 : e.sign * (D + t) + e.sign * 0 = e.sign * (D + t) := by ring
    have X : Hugs ρ (30 * L) (e.sign * (D + t)) (e.sign * (D + a * L)) u (movedTo e m x).trace := by
      rw [trace_movedTo]; exact (Ki x hx).frame _ _ fr
    have Y := Ke y hy
    have B0 : Hugs ρ (30 * L) (e.sign * (D + t)) (e.sign * (D + t)) (c s)
        (boxAt e 0 (d.edge h s).B) := Ae.frame _ _ f0
    have Bm : Hugs ρ (30 * L) (e.sign * (D + t)) (e.sign * (D + a * L)) u
        (boxAt e m (d.mid i).B) := Ai.frame _ _ fr
    have mT : ∀ T : Tube, (∀ k, k + 1 < T.n →
          Hugs ρ (30 * L) (e.sign * (D + a * L)) (e.sign * (D + a * L)) u (closure (T.patch k))) →
        OffTube e m T 0 y := by
      intro T hT' k _ hk
      have q : Hugs ρ (30 * L) (e.sign * (D + t)) (e.sign * (D + a * L)) u
          (closure (patchAt e m T k)) := by
        rw [closure_patchAt]; exact (hT' k hk).frame _ _ fr
      exact K.disjoint q Y r r'
    refine ⟨K.separation X Y r r', fun k _ hk => ?_, mT _ (Ti _ rfl),
      mT _ (held_long (ht.long i) Ui Ui2),
      K.disjoint X B0 r r', (K.disjoint Bm Y r r').symm⟩
    have q : Hugs ρ (30 * L) (e.sign * (D + t)) (e.sign * (D + t)) (c s)
        (closure (patchAt e 0 (d.edge h s).broad k)) := by
      rw [closure_patchAt]; exact (Te _ rfl k hk).frame _ _ f0
    exact (K.disjoint X q r r').symm
  · -- the two shields
    intro i h j a b hf s s' hss hs hs' y hy y' hy'
    obtain ⟨D, u, v, c, ⟨a0, at', -, -, t1⟩, -, -, Uc, -, -, -, -, -, Scc⟩ := cfg i h j a b hf
    have aL := at'.trans t1
    have t0 := a0.trans at'
    obtain ⟨Ke, -, -⟩ := held (ht.edge h s hs) (Uc s hs)
    obtain ⟨Ke', Ae', Te'⟩ := held (ht.edge h s' hs') (Uc s' hs')
    set t : ℝ := ((max a b : ℕ) : ℝ) * L with htm
    have K := Scc s s' hss
    have r := level D _ _ t0 t1 a0 aL
    have f0 : e.sign * (D + t) + e.sign * 0 = e.sign * (D + t) := by ring
    have B0 : Hugs ρ (30 * L) (e.sign * (D + t)) (e.sign * (D + t)) (c s')
        (boxAt e 0 (d.edge h s').B) := Ae'.frame _ _ f0
    refine ⟨K.separation (Ke y hy) (Ke' y' hy') r r, fun k _ hk => ?_, K.disjoint (Ke y hy) B0 r r⟩
    have q : Hugs ρ (30 * L) (e.sign * (D + t)) (e.sign * (D + t)) (c s')
        (closure (patchAt e 0 (d.edge h s').broad k)) := by
      rw [closure_patchAt]; exact (Te' _ rfl k hk).frame _ _ f0
    exact (K.disjoint (Ke y hy) q r r).symm


end IGBlueprint.Lib.N11_4Geo
