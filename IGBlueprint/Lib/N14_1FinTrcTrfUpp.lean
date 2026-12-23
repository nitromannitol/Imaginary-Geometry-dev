import IGBlueprint.Lib.N14_1FinTrcTrfDefs
import IGBlueprint.Lib.N14_1FinTrcTrfTst
import IGBlueprint.Lib.N14_1FinTrcFwdGte
import IGBlueprint.Lib.N14_1FinTrcFwdRdg
import IGBlueprint.Lib.N14_1FinTrcTrfArc

/-!
# The upper parts for two regions, from a chain of cuts

The gate lemma `cutLU` compares two chords which differ behind one cut. The chords after the two lower parts differ on both banks of the
crossing. `Chn`: they are joined by three further chords, such that neighbours differ behind one cut only. `ChainS`: such chains exist, with
uniform constants, when the upper part has a good path at all. This is a statement on plane regions and on words, there is no law in it.
`uppS_of_chain`: it gives `UppS`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_1FinFin
open IGBlueprint.Lib.N14_1FinTrcFwd (CutU CutLU cutLU)
open IGBlueprint.Lib.N9_3Fin (ext)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {k a B : ℝ} {L : ℕ} {s : Side} {P Q : Tst} {N : ℕ} {B' E B₁ ρ : ℝ} {d d' : ChordData} {R : Region}

/-- The two chords differ behind one cut, which does not meet the region `R`. -/
def Link (N : ℕ) (B E B₁ ρ : ℝ) (R : Region) (d d' : ChordData) : Prop :=
  ∃ h e e' u U v σ, CutU N B E B₁ ρ d d' h e e' u U v σ ∧ ∀ p ∈ R, ext u p = 0

/-- The chord ends at `∞`, and meets `∞` nowhere else. -/
def Ends (d : ChordData) : Prop := ∀ p ∈ closure half, d.f p = pole ↔ p = pole

/-- **A chain of four cuts.** -/
def Chn (N : ℕ) (B E B₁ ρ : ℝ) (R : Region) (d d' : ChordData) : Prop := ∃ b₁ b₂ b₃, Ends b₁ ∧ Ends b₂ ∧ Ends b₃ ∧
  Link N B E B₁ ρ R d b₁ ∧ Link N B E B₁ ρ R b₁ b₂ ∧ Link N B E B₁ ρ R b₂ b₃ ∧ Link N B E B₁ ρ R b₃ d'

/-- There is a good path of the region, from its start to its goal. -/
def Way (Q : Tst) (d : ChordData) : Prop := ∃ c : Curve, c.trace ⊆ closure half ∧ c.start = pt 0 ∧ c.finish = pole ∧
  UppG Q (c.map d.f)

theorem Link.symm (h : Link N B' E B₁ ρ R d d') : Link N B' E B₁ ρ R d' d := by
  obtain ⟨h, e, e', u, U, v, σ, H, hR⟩ := h
  refine ⟨h, e', e, u, U, v, σ, ⟨H.snd, H.fst, H.bdd', H.bdd, H.tu, H.rdg, H.one, H.tv, H.grad, H.supp, H.sgn, H.low, H.high, H.mark', H.mark,
    fun x hx => ?_, ?_⟩, hR⟩
  · rcases H.read x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨i, y, hy, z, hz, h1, h2, h3⟩
    · exact .inl ⟨h2, h1⟩
    · exact .inr (.inl ⟨h2, h1⟩)
    · exact .inr (.inr ⟨i, z, hz, y, hy, h2, h1, h3.symm⟩)
  · rcases H.goal with ⟨z, hz, h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨z, hz, h2, h1⟩
    · exact .inr ⟨h2, h1⟩

/-- Almost every chord is at its goal only at the end. -/
theorem ae_pole (hk : ordinary k) (hd : d.good) (hl : d.w.legal) (he : Ends d) : ∀ᵐ c ∂d.law k, c.finish = pole ∧ c.through {pole} = c := by
  have hfm : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) := N17_2Chart.aemeasurable_map half_compact hd.2.1.2 (ae_trace_half hk hd.1)
  have hZ : IsClosed ({pole} : Set Sph) := isClosed_singleton
  have hm : MeasurableSet {c : Curve | c.finish = pole ∧ c.through {pole} = c} :=
    (meas_finish hZ).inter (measurableSet_eq_fun (N37_3.measurable_through hZ) measurable_id)
  have h1 := ae_ends hk hd hl
  have h2 : ∀ᵐ c ∂chordal k d.w, (c.map d.f).start = d.launch ∧ (c.map d.f).finish = d.goal := ae_of_ae_map hfm h1
  have h3 : ∀ᵐ c ∂chordal k d.w, ∃ γ : ℝ → Sph, c = Curve.ofFun γ ∧ ContinuousOn γ I ∧ MapsTo γ I (closure half) ∧
      ∀ r ∈ Ico (0 : ℝ) 1, γ r ≠ pole := by
    filter_upwards [ae_fine_path hk hd.1] with c ⟨a, ha, e, _⟩
    obtain ⟨γ, ρ, σ, p⟩ := exists_par ha.reg.gen ha.reg.pos
    refine ⟨γ, by rw [← e, p.path], p.cont, p.shut, fun r hr => ?_⟩
    rw [(p.val r hr).1]
    exact OnePoint.coe_ne_infty _
  refine (ae_map_iff hfm hm).2 ?_
  filter_upwards [h2, h3] with c c2 h4
  obtain ⟨γ, e, c3, c4, c5⟩ := h4
  have hf : (c.map d.f).finish = pole := by rw [c2.2]; exact (he pole N4_5.pole_mem_closure_half).2 rfl
  refine ⟨hf, ?_⟩
  have hF : ContinuousOn (d.f ∘ γ) I := hd.2.1.2.comp c3 c4
  have e1 : c.map d.f = seg (d.f ∘ γ) 0 1 := by
    have h0 : c = seg γ 0 1 := by rw [e]; unfold seg; simp
    rw [h0]
    exact seg_map c3 I0 I1 c4 hd.2.1.2
  obtain ⟨x, hx, a1, a2, a3⟩ := seg_through hF I0 I1 hZ
  simp only [sub_zero, one_mul, zero_add] at a1 a2 a3
  have h4 : x = 1 := by
    by_contra hne
    have hx1 := lt_of_le_of_ne hx.2 hne
    exact c5 x ⟨hx.1, hx1⟩ ((he _ (c4 hx)).1 (a2 hx1))
  rw [e1, a3, h4]

theorem link_le {M : ℝ≥0∞} (hk : ordinary k) (hM : ∀ d d' h e e' u U v σ, CutU N B' E B₁ ρ d d' h e e' u U v σ → ∀ V : Set Sph, IsClosed V →
    ∀ A : Set Curve, MeasurableSet A → (∀ c ∈ A, c.finish ∈ V ∧ ∀ p ∈ c.trace, ext u p = 0) →
      d.law k {c | c.through V ∈ A} ≤ M * d'.law k {c | c.through V ∈ A})
    (h : Link N B' E B₁ ρ R d d') (he : Ends d) (he' : Ends d') {A : Set Curve} (hA : MeasurableSet A) (hR : ∀ c ∈ A, c.trace ⊆ R) :
    d.law k A ≤ M * d'.law k A := by
  obtain ⟨h, e, e', u, U, v, σ, H, h0⟩ := h
  have key : ∀ {x : ChordData}, x.good → x.w.legal → Ends x → x.law k A = x.law k {c | c.through {pole} ∈ A ∩ {c | c.finish = pole}} := fun hg hl hx => by
    refine measure_congr ?_
    filter_upwards [ae_pole hk hg hl hx] with c hc
    refine propext ⟨fun h1 => ?_, fun h1 => ?_⟩
    · show c.through {pole} ∈ _; rw [hc.2]; exact ⟨h1, hc.1⟩
    · have h2 : c.through {pole} ∈ _ := h1
      rw [hc.2] at h2; exact h2.1
  rw [key H.fst.good H.fst.legal he, key H.snd.good H.snd.legal he']
  exact hM d d' h e e' u U v σ H {pole} isClosed_singleton _ (hA.inter (meas_finish (A := {pole}) isClosed_singleton))
    fun c hc => ⟨hc.2, fun p hp => h0 p (hR c hc.1 hp)⟩

/-! ### The statement on the regions, and the assembly -/

/-- **There is a chain of cuts** when there is a good path at all. The constants are uniform. -/
def ChainS (s : Side) : Prop := ∀ (L : ℕ) (B : ℝ), 0 < B → ∃ (N : ℕ) (B' : ℝ), 0 < B' ∧
  ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 → ∀ e γ, ModelIn a θ γ → ∀ G, Fits a θ G (turn e γ) →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∃ E B₁ ρ : ℝ, ∀ X Z d d',
      TwoS (OutS s) s (inT s a θ (turn e γ) G σ) a L B X Z d d' → ∀ c t c' t' ℓ ℓ',
        Aft d (outT s a θ (turn e γ) G σ).E c t ℓ → Aft d' (outT s a θ (turn e γ) G σ).E c' t' ℓ' →
        LowG (outT s a θ (turn e γ) G σ) ℓ → LowG (outT s a θ (turn e γ) G σ) ℓ' →
        crs (outT s a θ (turn e γ) G σ).E ℓ = crs (outT s a θ (turn e γ) G σ).E ℓ' → Way (outT s a θ (turn e γ) G σ) (d.after c t) →
          Chn N B' E B₁ ρ (outT s a θ (turn e γ) G σ).R (d.after c t) (d'.after c' t')

theorem ends_after {ℓ : Curve} {X : Curve} {c : Stage} {t : ℝ≥0} (hX : Cur s X) (h : OutS s X d) (hA : Aft d Q.E c t ℓ) : Ends (d.after c t) := by
  have hC := N14_1FinTrcFwd.outS_cht hX h
  have hg := hA.rat.reg.geo hA.pos (N65_1Fin.le_top' hA.rat.life t)
  obtain ⟨U, hU⟩ := h.strip
  have hp : d.f pole = pole := hU.1.2.2
  intro p hp'
  show d.f (c.zipChart t p) = pole ↔ _
  constructor
  · intro h1
    have h2 : c.zipChart t p = pole := hC.inj (hg.maps hp') N4_5.pole_mem_closure_half (h1.trans hp.symm)
    rcases N7_3Fin.closed_cases hp' with ⟨z, hz, rfl⟩ | h3 | ⟨x, rfl⟩
    · exact absurd (h2 ▸ (hg.up ⟨z, hz, rfl⟩).1) N42_1Fin.pole_not_half
    · exact h3
    · exact absurd h2 (N27_4Fin.zip_ne_pole hg (N59_1Fin.real_mem x))
  · rintro rfl
    rw [hg.inf, hp]

/-- If no path is good, the good upper parts have probability `0`. -/
theorem null_of_no (hk : ordinary k) (hd : d.good) (hl : d.w.legal) (hn : ¬ Way Q d) {A : Set Curve}
    (hAm : MeasurableSet A) (hA : ∀ u ∈ A, UppG Q u) : d.law k A = 0 := by
  have hfm : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) := N17_2Chart.aemeasurable_map half_compact hd.2.1.2 (ae_trace_half hk hd.1)
  refine measure_eq_zero_iff_ae_notMem.2 ((ae_map_iff hfm hAm.compl).2 ?_)
  filter_upwards [ae_trace_half hk hd.1, ae_fine_path hk hd.1] with c h1 ⟨b, hb, e, h⟩ h3
  obtain ⟨γ, ρ, σ, p⟩ := exists_par hb.reg.gen hb.reg.pos
  have hc : c = Curve.ofFun γ := e.symm.trans p.path
  have h4 : b.path.finish = pole := StrongMarkov.path_finish' hb.reg.gen (h hl)
  refine hn ⟨c, h1, ?_, by rwa [e] at h4, hA _ h3⟩
  rw [hc, (ends_ofFun p.cont).1, p.start hb.reg.gen]

/-- **The upper parts, from the chains.** -/
theorem uppS_of_chain (hk : ordinary k) (h : ChainS s) : UppS s k := by
  intro L B hB
  obtain ⟨N, B', hB', a₀, b0, h⟩ := h L B hB
  refine ⟨a₀, b0, fun a ha θ h0 h1 e γ hγ G hG => ?_⟩
  obtain ⟨σ₀, s0, h⟩ := h a ha θ h0 h1 e γ hγ G hG
  refine ⟨σ₀, s0, fun σ i0 i1 => ?_⟩
  obtain ⟨E, B₁, ρ, h⟩ := h σ i0 i1
  obtain ⟨M, hM, hC⟩ := cutLU hk N B' E B₁ ρ hB'
  refine ⟨M * (M * (M * M)), ENNReal.mul_ne_top hM (ENNReal.mul_ne_top hM (ENNReal.mul_ne_top hM hM)), ?_⟩
  intro X Z d d' hT c t c' t' ℓ ℓ' hA hA' hℓ hℓ' hcr A hAm hAg
  have e1 := ends_after hT.cur hT.ch hA
  have e2 := ends_after hT.cur' hT.ch' hA'
  by_cases hw : Way (outT s a θ (turn e γ) G σ) (d.after c t)
  · obtain ⟨b₁, b₂, b₃, x1, x2, x3, l1, l2, l3, l4⟩ := h X Z d d' hT c t c' t' ℓ ℓ' hA hA' hℓ hℓ' hcr hw
    have hR : ∀ u ∈ A, u.trace ⊆ (outT s a θ (turn e γ) G σ).R := fun u hu => (hAg u hu).rcd
    calc (d.after c t).law k A ≤ M * b₁.law k A := link_le hk hC l1 e1 x1 hAm hR
      _ ≤ M * (M * b₂.law k A) := by gcongr; exact link_le hk hC l2 x1 x2 hAm hR
      _ ≤ M * (M * (M * b₃.law k A)) := by gcongr; exact link_le hk hC l3 x2 x3 hAm hR
      _ ≤ M * (M * (M * (M * (d'.after c' t').law k A))) := by gcongr; exact link_le hk hC l4 x3 e2 hAm hR
      _ = _ := by ring
  · rw [null_of_no hk hA.good hA.legal hw hAm hAg]; exact zero_le

end IGBlueprint.Lib.N14_1FinTrc
