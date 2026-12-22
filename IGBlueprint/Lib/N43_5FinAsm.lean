import IGBlueprint.Lib.N43_5FinDefs
import IGBlueprint.Lib.N27_3K1
import IGBlueprint.Lib.N28_1FinKnown
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N11_1FinCapGau
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N34_5FinFra
import IGBlueprint.Lib.N15_3Access
import IGBlueprint.Lib.N4_5ZR
import IGBlueprint.Lib.ChartChoice
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N37_3Correction

/-!
# Node 43.5: the assembly

`of_steps`: 43.3 and 43.4 (in the repaired wording) and the steps of `N43_5FinDefs` give the statement of 43.5.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (arm flip)

/-! ### The input 43.3 -/

theorem onSphere_dWin : onSphere dWin = disc := by
  show pt '' (win D : Set ℂ) = pt '' D
  have : (win D : Set ℂ) = D := Metric.isOpen_ball.interior_eq
  rw [this]

theorem exists_strip : ∃ (f : SphereMap) (a b : Sph), StripChart f (onSphere dWin) a b := by
  have h1 : (Complex.I) ∈ H := by show 0 < Complex.I.im; simp
  refine ⟨N34_5Fin.rmob Complex.I 1 h1 one_ne_zero, _, _, ⟨?_, rfl, rfl⟩, (Homeomorph.injective _).injOn⟩
  rw [onSphere_dWin]
  exact N34_5Fin.rmob_ext h1 (by simp) one_ne_zero

theorem shape_of (h3 : N43_3Fin.Statement flip) {K : ℝ} {w : Word} {z : ℂ} (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    Recovers (w.field K) id (N43_3Fin.matchingPair flip K w z) ∧
      ∀ᵐ h ∂w.field K, ∀ s : Side, let c := (armOf K w z s h).path
        c.Simple ∧ c.start = pt z ∧ c.finish ∈ s.physicalRay ∧ c.openTrace ⊆ half ∪ s.opp.physicalRay := by
  obtain ⟨f, a, b, hf⟩ := exists_strip
  have hb : Bornology.IsBounded (points dWin) := by
    show Bornology.IsBounded (win D : Set ℂ)
    have : (win D : Set ℂ) = D := Metric.isOpen_ball.interior_eq
    rw [this]; exact Metric.isBounded_ball
  have h := h3 K w dWin a b f z ∅ hK hw hz hb hf
  refine ⟨h.2.2.1, h.2.2.2.2.mono fun g hg s => ?_⟩
  obtain ⟨-, h1, h2, h3, h4, -⟩ := (hg s).1
  exact ⟨h1, h2, h3, h4⟩

theorem arcs_of (h3 : N43_3Fin.Statement flip) (h4 : N43_4Fin.Statement) {K : ℝ} {w : Word} {z : ℂ} (hK : 8 ≤ K)
    (hw : w.twoEnded K) (hz : z ∈ H) :
    ∀ᵐ h ∂w.field K, Arcs z (armOf K w z .left h).path (armOf K w z .right h).path := by
  filter_upwards [(shape_of h3 hK hw hz).2, h4 K w z z hK hw hz hz] with h h1 h2
  obtain ⟨a1, a2, a3, a4⟩ := h1 .left
  obtain ⟨b1, b2, b3, b4⟩ := h1 .right
  exact ⟨hz, a1, b1, a2, b2, a3, b3, a4, b4, (h2 .left).1.trans (ite_eq_left rfl)⟩

/-! ### The records -/

/-- The set removed by a marked arm. -/
def tr (a : MatchedArm) : Set ℂ := a.path.finiteTrace

theorem measurable_path : Measurable MatchedArm.path := by
  have h : Measurable fun a : MatchedArm => (a.incoming, a.gap, a.restart, a.path, a.finalGap) := comap_measurable _
  exact h.snd.snd.snd.fst

theorem measurableSet_tr {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {a : MatchedArm | Disjoint (tr a) O} := by
  have h := (measurable_path (N4_5ZR.measurableSet_meet hO)).compl
  convert h using 1
  ext a
  simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty, tr]

theorem isOpen_off (c : Curve) : IsOpen (off c) :=
  QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace c)

/-- The complement of an arm which ends on the real line is connected to the outside. -/
theorem connected_off {c : Curve} (h : c.finish ∉ half) : IsConnected (pt '' off c)ᶜ := by
  have e : (pt '' off c)ᶜ = halfᶜ ∪ c.trace := by
    ext p
    induction p using OnePoint.rec with
    | infty =>
      have h1 : (OnePoint.infty : Sph) ∉ pt '' off c := by rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty _ hx
      have h2 : (OnePoint.infty : Sph) ∉ half := by rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty _ hx
      simp [h1, h2]
    | coe x =>
      have h1 : (x : Sph) ∈ pt '' off c ↔ x ∈ off c := OnePoint.coe_injective.mem_set_image
      have h2 : (x : Sph) ∈ half ↔ x ∈ H := OnePoint.coe_injective.mem_set_image
      have h3 : x ∈ c.finiteTrace ↔ (x : Sph) ∈ c.trace := Iff.rfl
      rw [mem_compl_iff, mem_union, mem_compl_iff, h1, h2, ← h3]
      show ¬ (x ∈ H ∧ x ∉ c.finiteTrace) ↔ _
      tauto
  rw [e]
  refine IsConnected.union ⟨c.finish, h, ?_⟩ N15_3Acc.isConnected_compl_half ?_
  · exact ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  · rw [N19_2.trace_eq_range]; exact isConnected_range c.rep.continuous

theorem bankChart_mono {A B : Set ℂ} (h : B ⊆ A) {r : ℝ} {f : ℂ → ℂ} (hf : bankChart A r f) (hm : MapsTo f (halfDisk r) B) :
    bankChart B r f :=
  ⟨hf.1, hf.2.1, hf.2.2.1, hm, fun x hx L hL hc => hf.2.2.2.2 x hx L (hL.trans h) hc⟩

theorem harmonicDist_regular {m : ℂ → ℝ} (hm : Mean m) : HarmonicDist (regular hWin m) H := by
  refine ⟨m, hm.1, fun φ hφ => ?_⟩
  exact N25_2.regular_apply (N37_3Cy.locInt_harmH hm.1) φ

/-- The bank on the real line, seen first by one arm and then by both. -/
theorem inherits_trans {A B : Set ℂ} {m : ℂ → ℝ} {T M : HField} (hm : Mean m) (hB : IsOpen B) (hAH : A ⊆ H)
    (hBA : B ⊆ A) (hT : HarmonicDist T A) (hM : HarmonicDist M B) (h1 : inheritsOn H A (regular hWin m) T)
    (h2 : inheritsOn A B T M) : inheritsOn H B (regular hWin m) M := by
  intro r f hf hB' s hs
  have hA' : MapsTo f (halfDisk r) A := fun w hw => hBA (hB' hw)
  obtain ⟨u, u1, u2, u3⟩ := h1 r f hf hA' s hs
  obtain ⟨v, v1, v2, v3⟩ := h2 r f (bankChart_mono hAH hf hA') hB' s hs
  obtain ⟨g₀, a1, a2⟩ := harmonicDist_regular hm
  obtain ⟨g₁, b1, b2⟩ := hT
  obtain ⟨g₂, c1, c2⟩ := hM
  have hBH : B ⊆ points hWin := hBA.trans hAH
  have a1' : Harmonic B g₀ := fun w hw => a1 w (hAH (hBA hw))
  have a2' : Represents (regular hWin m) B g₀ := fun φ hφ => a2 φ (hφ.trans (hBA.trans hAH))
  have b1' : Harmonic B g₁ := fun w hw => b1 w (hBA hw)
  have b2' : Represents T B g₁ := fun φ hφ => b2 φ (hφ.trans hBA)
  refine ⟨u + v, fun w hw => (u1 w hw).add (v1 w hw), fun w hw => ?_, fun w hw => ?_⟩
  · have hw' : f w ∈ B := hB' ⟨hw.1, Metric.ball_subset_ball hs.2.le hw.2⟩
    have e1 := u2 hw
    have e2 := v2 hw
    simp only [Function.comp_apply] at e1 e2 ⊢
    rw [Pi.add_apply, e1, e2, N27_3K1.hvalue_sub hB hBH b1' a1' b2' a2' hw',
      N27_3K1.hvalue_sub hB hBH c1 b1' c2 b2' hw', N27_3K1.hvalue_sub hB hBH c1 a1' c2 a2' hw']
    ring
  · rw [Pi.add_apply, Pi.add_apply, u3 w hw, v3 w hw]; ring

/-! ### The assembly -/

theorem mean_word (K : ℝ) (w : Word) : Mean (w.mean K) := by
  have h := N37_3.mean_spec K w
  refine ⟨h.1, ?_⟩
  obtain ⟨C, hC⟩ := h.2.1
  exact ⟨C, fun z hz => hC z hz⟩

theorem kern_arm (h3 : N43_3Fin.Statement flip) {K : ℝ} {w : Word} {z : ℂ} (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H)
    (s : Side) {T : HField → HField}
    (hg : GreenGiven (w.field K) (readSigma (w.field K) (armOf K w z s)) id T (fun h => off (armOf K w z s h).path))
    (hp : ∀ᵐ h ∂w.field K, HarmonicDist (T h) (off (armOf K w z s h).path)) :
    Kern (w.field K) (armOf K w z s) tr T := by
  obtain ⟨-, f, hf, he⟩ := (shape_of h3 hK hw hz).1
  refine ⟨?_, fun O hO _ => measurableSet_tr hO, ae_of_all _ fun h => isOpen_off _, hg, hp⟩
  have h1 : AEMeasurable (N43_3Fin.matchingPair flip K w z) (w.field K) := ⟨f, hf, he.mono fun _ h => h.symm⟩
  cases s
  · exact measurable_fst.comp_aemeasurable h1
  · exact measurable_snd.comp_aemeasurable h1

/-- **43.5 from 43.3, 43.4 and the steps.** -/
theorem of_steps (h3 : N43_3Fin.Statement flip) (h4 : N43_4Fin.Statement) (hA : ArmStep) (hJ : JoinStep) (hO : OddStep)
    (hG : GrowStep) (hP : PieceStep) (hU : UniqStep) (hF : FillStep) : Statement := by
  intro K w z hK hw hz
  have hm := mean_word K w
  have hfd := N11_1FinCap.gff_field w K
  have arcs := arcs_of h3 h4 hK hw hz
  set P := w.field K with hPdef
  obtain ⟨T₁, g₁, p₁⟩ := hA K w z .left hK hw hz
  obtain ⟨T₂, g₂, p₂⟩ := hA K w z .right hK hw hz
  set F₁ := armOf K w z .left with hF₁
  set F₂ := armOf K w z .right with hF₂
  have k₁ : Kern P F₁ tr T₁ := kern_arm h3 hK hw hz .left g₁ (p₁.mono fun h hh => hh.1.1)
  have k₂ : Kern P F₂ tr T₂ := kern_arm h3 hK hw hz .right g₂ (p₂.mono fun h hh => hh.1.1)
  obtain ⟨M, hM, k⟩ := hJ P _ F₁ F₂ tr tr T₁ T₂ hm hfd k₁ k₂
  have fin1 : ∀ {s : Side} {c : Curve}, c.finish ∈ s.physicalRay → c.finish ∉ half := by
    rintro s c ⟨x, -, hx⟩ ⟨y, hy, hxy⟩
    have : y = (x : ℂ) := OnePoint.coe_injective (hxy.trans hx.symm)
    rw [this] at hy
    exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < ((x : ℝ) : ℂ).im from hy))
  have o₁ := hO P _ F₁ (fun h => ((F₁ h, F₂ h), M h)) tr (fun y => tr y.1.1 ∪ tr y.1.2) T₁ M hm hfd k₁ k
    (N30_2Ker.readSigma_mono (f := fun y => y.1.1) (measurable_fst.comp measurable_fst) (ae_of_all _ fun _ => rfl))
    (arcs.mono fun h hh => ⟨subset_union_left, connected_off (fin1 hh.endL)⟩)
  have o₂ := hO P _ F₂ (fun h => ((F₁ h, F₂ h), M h)) tr (fun y => tr y.1.1 ∪ tr y.1.2) T₂ M hm hfd k₂ k
    (N30_2Ker.readSigma_mono (f := fun y => y.1.2) (measurable_snd.comp measurable_fst) (ae_of_all _ fun _ => rfl))
    (arcs.mono fun h hh => ⟨subset_union_right, connected_off (fin1 hh.endR)⟩)
  have fits : ∀ᵐ h ∂P, Fits K z (F₁ h).path (F₂ h).path (T₁ h) (T₂ h) (M h) := by
    filter_upwards [arcs, p₁, p₂, k.harm, o₁, o₂, hG P _ _ _ M hm hfd k] with h a b c d e f g
    exact ⟨a, b.1, c.1, d, e, f, g⟩
  have kn := hF P _ z F₁ F₂ tr tr T₁ T₂ M hm hfd k₁ k₂ k
    (arcs.mono fun h hh x hx => by
      have : pt x ∈ (F₁ h).path.trace ∩ (F₂ h).path.trace := ⟨hx.1.2, hx.2⟩
      rw [hh.meet] at this
      exact OnePoint.coe_injective this)
    ⟨{h | Fits K z (F₁ h).path (F₂ h).path (T₁ h) (T₂ h) (M h)}, fits, fun h hh h' hh' e1 e2 e3 e4 φ hφ =>
      hU K z _ _ _ _ _ _ _ _ hh (by rw [e3, e4]; exact hh') e1 e2 φ hφ⟩
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨g, hg, hgM⟩ := N22_1Fin.known_factor (P := P) (F := fun h => (F₁ h, F₂ h)) (M := M) fun B hB =>
    N22_1Fin.known_read (kn B hB)
  have e := N30_2Ker.readSigma_pair_eq (P := P) (F := fun h => (F₁ h, F₂ h)) (G := M) hg (hgM.mono fun _ h => h.symm)
  have green := k.green
  rw [e] at green
  have a1 : ∀ h, off2 (F₁ h).path (F₂ h).path ⊆ off (F₁ h).path := fun h => sdiff_subset_sdiff_right subset_union_left
  have a2 : ∀ h, off2 (F₁ h).path (F₂ h).path ⊆ off (F₂ h).path := fun h => sdiff_subset_sdiff_right subset_union_right
  refine ⟨M, green, ?_, fun s => ?_⟩
  · filter_upwards [fits, p₁, k.isOpen] with h f p o
    exact ⟨hP K z _ _ _ _ _ hK f, inherits_trans hm o sdiff_subset (a1 h) p.1.1 f.harm p.2 f.oddL⟩
  · cases s
    · exact ⟨T₁, g₁, fits.mono fun h f => ⟨f.pieceL.1, f.oddL⟩⟩
    · exact ⟨T₂, g₂, fits.mono fun h f => ⟨f.pieceR.1, f.oddR⟩⟩

end IGBlueprint.Lib.N43_5Fin
