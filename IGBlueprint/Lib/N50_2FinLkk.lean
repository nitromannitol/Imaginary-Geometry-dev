import IGBlueprint.Lib.N50_2FinLkj

/-!
# Node 50.2, `KerStep`: the record, from the two laws

`recStep_of : InnStep → LenStep → SiteStep → RecStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N34_5Fin (wls)
open IGBlueprint.Lib.N36_2Fin (flw inR lawR inR_null enc dcd meas_enc meas_dcd dcd_enc Codd)
open IGBlueprint.Lib.N57_2Fin (cond_ae cond_fibre Jc)
open IGBlueprint.Lib.N48_2Fin.Prj (slice_ker)
open IGBlueprint.Lib.N63_1Fin (wd Dep outC)

/-- The codes of the two walls. -/
abbrev RS2 : Type := (N28_2Fin.RayStd × N28_2Fin.RayStd) × (N28_2Fin.RayStd × N28_2Fin.RayStd)

/-- What is known of almost every sample. -/
structure Gsm (K : ℝ) (z : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i j : ℕ) (X : PlaneField → RS2 × (Side → ℝ)) (f : PlaneField → HField)
    (q : (Walls × Walls) × HField → (Side → ℝ) × HField) (h : PlaneField) : Prop where
  inn : h ∈ inR (dual K) (z i) (z j)
  lk : Lk K z L R h i j
  site : (hst K z L R h i j).clean → Site (hst K z L R h i j)
  c1 : dcd (X h).1.1 = wls (L i h) (R i h)
  c2 : dcd (X h).1.2 = wls (L j h) (R j h)
  e1 : (X h).1.1 = enc (wls (L i h) (R i h))
  e2 : (X h).1.2 = enc (wls (L j h) (R j h))
  rd : q (wal2 L R i j h, (hst K z L R h i j).v) = ((X h).2, f h)
  dep : (hst K z L R h i j).clean → (X h).2 = depth (hst K z L R h i j) ∧ f h = field (hst K z L R h i j)
  fct : (hst K z L R h i j).clean → Fct K (depth (hst K z L R h i j)) (field (hst K z L R h i j))
  uni : ∀ l l' : Lens, l.atWalls (dual K) (wls (L j h) (R j h)) .left → l.scaled → l'.atWalls (dual K) (wls (L j h) (R j h)) .left → l'.scaled →
    ∀ p ∈ points (l.window (z j)), p ∈ points (l'.window (z j)) → l.window (z j) = l'.window (z j) ∧
      low (hst K z L R h i j) l = low (hst K z L R h i j) l'

variable {K : ℝ} {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {i j : ℕ} {X : PlaneField → RS2 × (Side → ℝ)} {f : PlaneField → HField}
  {q : (Walls × Walls) × HField → (Side → ℝ) × HField} {h h₀ : PlaneField}

/-- Two samples with the same codes. -/
theorem Gsm.wal (G : Gsm K z L R i j X f q h) (G₀ : Gsm K z L R i j X f q h₀) (e : X h = X h₀) :
    wls (L i h) (R i h) = wls (L i h₀) (R i h₀) ∧ wls (L j h) (R j h) = wls (L j h₀) (R j h₀) :=
  ⟨by rw [← G.c1, e, G₀.c1], by rw [← G.c2, e, G₀.c2]⟩

theorem Gsm.cln (G : Gsm K z L R i j X f q h) (G₀ : Gsm K z L R i j X f q h₀) (e : X h = X h₀) (hc : (hst K z L R h₀ i j).clean) :
    (hst K z L R h i j).clean := by
  refine ⟨G.lk.iff.1 G.inn, ?_⟩
  have h2 : (diskAt (dual K) (wls (L i h₀) (R i h₀)) .right (z j - z i)).cleanUpper (dual K) (z i) (wls (L i h₀) (R i h₀)) := hc.2
  rw [← (G.wal G₀ e).1] at h2
  exact h2

theorem Gsm.bnk (G : Gsm K z L R i j X f q h) (hc : (hst K z L R h i j).clean) (s : Side) :
    outC K ((X h).2, f h) s = bnk (hst K z L R h i j) s := by
  rw [(G.dep hc).1, (G.dep hc).2]
  exact bnk_eq (d := hst K z L R h i j) (G.fct hc) s

theorem Gsm.same (G : Gsm K z L R i j X f q h) (G₀ : Gsm K z L R i j X f q h₀) (e : X h = X h₀) (eb : bks K ((X h).2, f h) = bks K ((X h₀).2, f h₀))
    (hc : (hst K z L R h₀ i j).clean) : Same (hst K z L R h₀ i j) (hst K z L R h i j) := by
  have hc' := G.cln G₀ e hc
  refine ⟨rfl, rfl, rfl, (G.wal G₀ e).1, (G.wal G₀ e).2, ?_, funext fun s => ?_⟩
  · rw [← (G.dep hc').1, ← (G₀.dep hc).1, e]
  · rw [← G.bnk hc', ← G₀.bnk hc]
    cases s
    · exact congrArg Prod.fst eb
    · exact congrArg Prod.snd eb

/-- The points of the lenses. -/
abbrev dn : ℕ → ℂ := TopologicalSpace.denseSeq ℂ

/-- The field of the lens at the point `n`. -/
def lwn (K : ℝ) (z : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i j n : ℕ) (h : PlaneField) : HField :=
  low (hst K z L R h i j) (lnA (dual K) (z j) (wal2 L R i j h).2 (dn n))

/-- The fields of the lenses other than the one at the point `n`. -/
def oth (K : ℝ) (z : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i j n : ℕ) (h : PlaneField) : ℕ → HField :=
  fun r => if AtL (dual K) (z j) (wal2 L R i j h).2 (dn r) ∧
    (lnA (dual K) (z j) (wal2 L R i j h).2 (dn r)).window (z j) ≠ (lnA (dual K) (z j) (wal2 L R i j h).2 (dn n)).window (z j) then
      lwn K z L R i j r h else 0

/-- The condition for the lens at the point `n`. -/
def cnd (K : ℝ) (z : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i j n : ℕ) (h : PlaneField) : (RS2 × HField) × (ℕ → HField) :=
  (((enc (wls (L i h) (R i h)), enc (wls (L j h) (R j h))), (hst K z L R h i j).v), oth K z L R i j n h)

/-- **One sample**: from the law of the lenses given the record to the point data. -/
theorem pt_of {μ : Measure PlaneField} (hf : Measurable f) (hq : Measurable q) (G₀ : Gsm K z L R i j X f q h₀)
    (hc : (hst K z L R h₀ i j).clean) (hG : ∀ᵐ h ∂μ, Gsm K z L R i j X f q h ∧ X h = X h₀ ∧ bks K ((X h).2, f h) = bks K ((X h₀).2, f h₀))
    (hgood : N47_2FinLaw.GoodAt K (N64_2Fin.base K (wd K (X h₀).2)) (bks K ((X h₀).2, f h₀)).1 (bks K ((X h₀).2, f h₀)).2 ((μ.map f).map (centeredOut (dual K))))
    (hlen : ∀ n, InU (dual K) (z i) (z j) (wal2 L R i j h₀) (dn n) → Given μ (cnd K z L R i j n) (lwn K z L R i j n) fun _ => Jc K) :
    Pt (hst K z L R h₀ i j) (fun h => hst K z L R h i j) μ f (cnd K z L R i j) dn := by
  have hsame : ∀ᵐ h ∂μ, Same (hst K z L R h₀ i j) (hst K z L R h i j) := hG.mono fun h ⟨a, b, c⟩ => a.same G₀ b c hc
  -- the field of a lens through a point
  have hlow : ∀ᵐ h ∂μ, ∀ n l, Lwa (hst K z L R h₀ i j) l → dn n ∈ points (l.window (z j)) →
      AtL (dual K) (z j) (wal2 L R i j h).2 (dn n) ∧ (lnA (dual K) (z j) (wal2 L R i j h).2 (dn n)).window (z j) = l.window (z j) ∧
        lwn K z L R i j n h = low (hst K z L R h i j) l := by
    filter_upwards [hG] with h ⟨a, b, c⟩ n l hl hn
    have hl1 : l.atWalls (dual K) (wls (L j h) (R j h)) .left := by rw [(a.wal G₀ b).2]; exact hl.1
    have h1 : AtL (dual K) (z j) (wls (L j h) (R j h)) (dn n) := lnA_spec hl1 hl.2 hn
    obtain ⟨h2, h3⟩ := a.uni _ l h1.1 h1.2.1 hl1 hl.2 _ h1.2.2 hn
    exact ⟨h1, h2, h3⟩
  refine ⟨hf, hsame, ?_, G₀.fct hc, ?_, ?_, fun l hl => lens_ne hl.1, ?_⟩
  · filter_upwards [hG] with h ⟨a, b, c⟩ using (a.dep (a.cln G₀ b hc)).2
  · filter_upwards [hG, hsame] with h ⟨a, b, c⟩ s
    rw [← s.dep]; exact a.fct (a.cln G₀ b hc)
  · have e1 : (bks K ((X h₀).2, f h₀)).1 = bnk (hst K z L R h₀ i j) .left := G₀.bnk hc .left
    have e2 : (bks K ((X h₀).2, f h₀)).2 = bnk (hst K z L R h₀ i j) .right := G₀.bnk hc .right
    rw [e1, e2, (G₀.dep hc).1] at hgood
    exact hgood
  · intro n l hl hsub hn
    have hA : AtL (dual K) (z j) (wls (L j h₀) (R j h₀)) (dn n) := lnA_spec hl.1 hl.2 hn
    have hin : InU (dual K) (z i) (z j) (wal2 L R i j h₀) (dn n) := by
      refine ⟨hA, ?_⟩
      have h1 := (G₀.uni _ l hA.1 hA.2.1 hl.1 hl.2 _ hA.2.2 hn).1
      show onSphere ((lnA (dual K) (z j) (wls (L j h₀) (R j h₀)) (dn n)).window (z j)) ⊆ _
      rw [h1]; exact hsub
    have g := hlen n hin
    have g' : Given μ (cnd K z L R i j n) (fun h => low (hst K z L R h i j) l) fun _ => Jc K := by
      have e : lwn K z L R i j n =ᵐ[μ] fun h => low (hst K z L R h i j) l := hlow.mono fun h h1 => (h1 n l hl hn).2.2
      refine ⟨g.1, g.2.1.congr e, g.2.2.1, g.2.2.2.1, fun A B hA hB => ?_⟩
      rw [← g.2.2.2.2 A B hA hB]
      exact measure_congr (e.mono fun h h1 => propext (by
        show (_ ∧ low _ l ∈ B) ↔ (_ ∧ lwn K z L R i j n h ∈ B)
        rw [show lwn K z L R i j n h = low (hst K z L R h i j) l from h1]))
    refine ⟨g', ⟨g.1, fun x => (q ((dcd x.1.1.1, dcd x.1.1.2), x.1.2)).2, ?_, ?_⟩, fun l' hl' hne => ?_⟩
    · have m1 : Measurable fun x : (RS2 × HField) × (ℕ → HField) => ((dcd x.1.1.1, dcd x.1.1.2), x.1.2) :=
        ((meas_dcd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
          (meas_dcd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))).prodMk (measurable_snd.comp measurable_fst)
      exact measurable_snd.comp (hq.comp m1)
    · filter_upwards [hG] with h ⟨a, b, c⟩
      show (q ((dcd (enc _), dcd (enc _)), _)).2 = _
      rw [← a.e1, ← a.e2, a.c1, a.c2]
      exact congrArg Prod.snd a.rd
    · obtain ⟨r, hr⟩ := lens_ne hl'.1
      refine ⟨g.1, fun x => x.2 r, (measurable_pi_apply r).comp measurable_snd, ?_⟩
      filter_upwards [hlow] with h h1
      obtain ⟨a1, a2, a3⟩ := h1 r l' hl' hr
      obtain ⟨b1, b2, b3⟩ := h1 n l hl hn
      show oth K z L R i j n h r = _
      unfold oth
      rw [ite_eq_left ⟨a1, by rw [a2, b2]; exact hne⟩]
      exact a3

end IGBlueprint.Lib.N50_2Fin
