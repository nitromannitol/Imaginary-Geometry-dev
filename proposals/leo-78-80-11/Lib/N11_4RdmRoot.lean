import IGBlueprint.Lib.N11_4RdmGeo
import IGBlueprint.Lib.N11_4RdmFlank
import IGBlueprint.Lib.N11_4JnTie
import IGBlueprint.Lib.S2_ReadUpMain
import IGBlueprint.Lib.N11_4TspRed

/-!
# Node 11.4: the redrawn middle and the reading of the redrawn chord

`RedrawPiecesC` is `RedrawPiecesT` with one more hypothesis: the redrawn chord between the shields charges the test.
Without it the statement asks too much (`needs_box`): the clause `meets₁` forces the region between the shields to meet the
middle box of the upper end, and nothing in the labels puts that box between the shields.

`redrawPiecesC` proves it for every profile with both walls. Where the redrawn chord does not charge the test there is
nothing to show in the record, so it serves in the same place.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Rdm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.R11w.Crl IGBlueprint.R11w.Jn
open IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rec IGBlueprint.R11w.Wall IGBlueprint.Root11_4Redraw

/-- `RedrawPiecesT` for the shields between which the redrawn chord charges the test. -/
def RedrawPiecesC (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A → ∀ J₀ J₁ : Junction,
    MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
    ∃ Dmin : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out, ∀ D₀ D₁ : ℝ,
      Dmin ≤ D₀ → Dmin ≤ D₁ →
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ →
      (C.mTest L D out false).Nonempty →
      (Crl.midIndex C out .bottom : ℕ) = J₀.i → (Crl.midIndex C out .top : ℕ) = J₁.i →
      (C.h .bottom : ℕ) = J₀.h → (C.h .top : ℕ) = J₁.h →
      C.shieldHeight L D .bottom = J₀.deep D₀ → C.shieldHeight L D .top = J₁.deep D₁ →
      ∀ w ∈ C.wTest p L D, p.redraw k (shields w) (C.mTest L D out false) ≠ 0 →
        ∃ (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ),
          (∀ s, -2 < r₀ s) ∧ (∀ s, -2 < r₁ s) ∧ (∀ s, Measurable (ρ s)) ∧
          RedrawnMiddle k J₀ J₁ (redrawData k p (shields w)) (flanks w) D₀ D₁ r₀ r₁ ρ N₀ B₀ ∧
          ReadUpR k J₀ J₁ (redrawData k p (shields w)) (flanks w) D₀ D₁ (p.redraw k (shields w))
            (C.mTest L D out false) (C.middle L D out)

theorem pieces_charged {k : ℝ} {p : Profile} (h : RedrawPiecesT k p) : RedrawPiecesC k p := by
  filter_upwards [h] with L h A hA J₀ J₁ e a b c d f g
  obtain ⟨Dm, h⟩ := h A hA J₀ J₁ e a b c d f g
  exact ⟨Dm, fun C hC D hD out D₀ D₁ h0 h1 l0 l1 t0 t1 n i0 i1 e0 e1 s0 s1 w hw _ =>
    h C hC D hD out D₀ D₁ h0 h1 l0 l1 t0 t1 n i0 i1 e0 e1 s0 s1 w hw⟩

/-- The redrawn departures between two usable shields. -/
theorem redraw_departed {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) {S : Shields}
    (hS : usable S) {J₀ : Junction} (ok₀ : J₀.OK) (D₀ : ℝ) :
    ∀ᵐ u ∂fr k J₀ (redrawData k p S) D₀, Departed J₀ (redrawData k p S) D₀ u (sd k J₀ (redrawData k p S) D₀ u) := by
  obtain ⟨hg, hl, hla, hgo⟩ := redraw_good hk hp hS
  exact departed hk hg hl hla hgo (N13_1Fin.btw_of_usable hS).emb.inj (redraw_inner hk h1 hS) ok₀ D₀

/-- **The condition is needed**: if the redrawn chord departs at all, `RedrawnMiddle` puts a point of the region between the
shields on the middle box of the upper end. -/
theorem needs_box {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) {S : Shields}
    (hS : usable S) {J₀ J₁ : Junction} (ok₀ : J₀.OK) (htop : J₁.e = .top) {c : Side → Curve} {D₀ D₁ : ℝ}
    {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (h : RedrawnMiddle k J₀ J₁ (redrawData k p S) c D₀ D₁ r₀ r₁ ρ N₀ B₀) (hne : fr k J₀ (redrawData k p S) D₀ ≠ 0) :
    ∃ q ∈ (redrawData k p S).region, dilation (Real.exp (-h₁ J₁ D₁)) q ∈ (box₁ J₁).box.area := by
  have : (ae (fr k J₀ (redrawData k p S) D₀)).NeBot := ae_neBot.2 hne
  obtain ⟨u, ok, dep⟩ := (Eventually.and h (redraw_departed hk hp h1 hS ok₀ D₀)).exists
  obtain ⟨_, ⟨q, hq, rfl⟩, ha⟩ := ok.meets₁
  obtain ⟨-, -, -, -, -, st, t, hc, -, ht, -, hde, -⟩ := dep
  obtain ⟨U, hU, hch⟩ := StrongMarkov.segChart_chord hc ht
  have hq' : StrongMarkov.segChart (st.segment t) q ∈ half := by
    have h2 := mem_image_of_mem (StrongMarkov.segChart (st.segment t)) hq
    rw [hch.1.1.2.2.1.image_eq] at h2
    obtain ⟨z, -, rfl⟩ := hU
    exact (connectedComponentIn_subset _ _ h2).1
  refine ⟨_, mem_image_of_mem _ hq', ?_⟩
  have e1 : (sd k J₀ (redrawData k p S) D₀ u).f q =
      (redrawData k p S).f (StrongMarkov.segChart (st.segment t) q) := by rw [hde]; rfl
  have h3 : dilation (Real.exp (-(J₁.e.sign * h₁ J₁ D₁))) ((sd k J₀ (redrawData k p S) D₀ u).f q) ∈
      (box₁ J₁).box.area := ha
  rw [e1, htop] at h3
  have e2 : -(End.top.sign * h₁ J₁ D₁) = -h₁ J₁ D₁ := by
    show -(1 * h₁ J₁ D₁) = _
    rw [one_mul]
  rwa [e2] at h3

/-- **The redrawn middle and the reading of the redrawn chord**, for a profile with both walls. -/
theorem redrawPiecesC {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) :
    RedrawPiecesC k p := by
  refine Eventually.of_forall fun L A hA J₀ J₁ E hb ht ep eL eA eB => ?_
  obtain ⟨Du, hup⟩ := read_up_redraw_unif hk hp E.ok₀ E.ok₁ hb ht
  refine ⟨max Du (100 * J₀.L + |J₀.H| + |J₁.H| + 1), ?_⟩
  intro C hC D hD out D₀ D₁ h0 h1' l0 l1 t0 t1 hne i0 i1 e0 e1 s0 s1 w hw hch
  have hS : usable (shields w) := hw.1.1
  have gt := redrawWeight_gt hk hp
  have op := open_trace hk h1 hS
  refine ⟨fun s => s.select (p.redrawWeight k .left) (p.redrawWeight k .right),
    fun s => s.select (p.redrawWeight k .left) (p.redrawWeight k .right),
    fun s _ => s.select (p.redrawWeight k .left) (p.redrawWeight k .right), 1,
    |p.redrawWeight k .left| + |p.redrawWeight k .right|, ?_, ?_, fun _ => measurable_const, ?_, ?_⟩
  · intro s; cases s
    exacts [gt .left, gt .right]
  · intro s; cases s
    exacts [gt .left, gt .right]
  · have fl₀ := flanks_tied E.ok₀ eA ep hb eL e0 s0 hw.1 (hw.2 .bottom)
    have fl₁ := flanks_tied E.ok₁ eB (E.profile.symm.trans ep) ht (E.scale.symm.trans eL) e1 s1 hw.1 (hw.2 .top)
    have hq : ∃ q ∈ (redrawData k p (shields w)).region,
        dilation (Real.exp (-h₁ J₁ D₁)) q ∈ (box₁ J₁).box.area := by
      obtain ⟨x, hx, hxo⟩ : ∃ x ∈ C.mTest L D out false, x.openTrace ⊆ (redrawData k p (shields w)).region := by
        by_contra hn
        push Not at hn
        exact hch (measure_mono_null hn (ae_iff.1 op))
      have hf := hx.2 .top
      rw [l1, t1] at hf
      have lab := E.ok₁.models.midBox J₁.i
      have hv := (E.ok₁.valid.1 J₁.i).1
      obtain ⟨q, hq, ha⟩ := passes_area hv hx.1.1 hf.1
      refine ⟨q, hxo hq, ?_⟩
      have e2 : -(End.top.sign * h₁ J₁ D₁) = -h₁ J₁ D₁ := by
        show -(1 * h₁ J₁ D₁) = _
        rw [one_mul]
      rw [e2] at ha
      have e3 : (box₁ J₁).box = (J₁.A.mid J₁.i).B := lab.box
      rw [e3]
      exact ha
    filter_upwards [redraw_departed hk hp h1 hS E.ok₀ D₀, N11_4Tsp.redraw_stub hk hp h1 hS E.ok₀ D₀] with u hu hst
    exact mid_ok E hb ht hS (redraw_good hk hp hS).1 ((le_max_right _ _).trans h0) ((le_max_right _ _).trans h1')
      fl₀ fl₁ hq hu hst
  · exact hup (shields w) hS D₀ D₁ ((le_max_left _ _).trans h0) ((le_max_left _ _).trans h1') A C L D out l0 l1 t0 t1
      (flanks w) (op.mono fun x hx _ => hx)

end IGBlueprint.R11w.Rdm

end
