import IGBlueprint.Lib.N7_4FinC
import IGBlueprint.Lib.N8_1FinVal
import IGBlueprint.Lib.N8_1FinFit
import IGBlueprint.Lib.N1_1Mirror

/-!
# Node 7.4: the line of a field and the line of its reading in a region

`line_eq`: the line of a word in a region and the line of the ambient field are the same curve, as soon
as one of them stays in a common window of the two domains.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb)
open IGBlueprint.Lib.N17_2Chart (aff)

local notation "I" => unitInterval

/-- The path-level facts of a line. -/
structure Line (c : Curve) : Prop where
  zero : c.run 0 = pt 0
  sub : c.trace ⊆ closure half
  inj : InjOn c.run (Ico 0 1)
  alive : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole

/-- The curve stays in the window of the coordinate `K` until it ends, there or at the pole. -/
def InWin (K : ℂ → ℂ) (c : Curve) : Prop :=
  (∀ t ∈ Ico (0 : ℝ) 1, ∃ z ∈ ball (0 : ℂ) 1, c.run t = pt (K z)) ∧
    (c.run 1 = pole ∨ ∃ z ∈ ball (0 : ℂ) 1, c.run 1 = pt (K z))

/-- **The path of a ready word is a line.** -/
theorem ae_line {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    ∀ᵐ h ∂w.field k, Line (graphPath k w h) := by
  obtain ⟨h1, h2, h3, h4⟩ := N8_1Fin.rdr_spec hk hw
  have h5 : ∀ᵐ c ∂chordal k w, 0 < (N8_1Fin.rdr k w c).life := by
    have h := N6_2Assembly.ae_life_pos hk hw
    rw [← h2] at h
    exact ae_of_ae_map h1.aemeasurable h
  have h6 : ∀ᵐ c ∂chordal k w, Line c := by
    filter_upwards [h3, h5] with c hc hl
    obtain ⟨hp, hf⟩ := hc
    have ht := path_tame hf.gen hf.simple hl
    have hi := run_inj hf.gen hf.simple hl
    rw [hp] at ht hi
    exact ⟨ht.1, ht.2.1, hi, ht.2.2.1⟩
  rw [← N15_6.paired_fst hk.1 hw.1] at h6
  exact ae_graph hk.1 hw.1 (Q := fun x => Line x.1) (ae_of_ae_map measurable_fst.aemeasurable h6)

/-- A path of a word with no threshold on the side opposite to `s` is simple. -/
theorem ae_simple_line {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) {s : Side}
    (hopp : ∀ r, 0 ≤ r → -2 < w.cum s.opp r) : ∀ᵐ h ∂w.field k, (graphPath k w h).Simple := by
  have h6 := N8_1Fin.ae_simple hk hw hopp
  rw [← N15_6.paired_fst hk.1 hw.1] at h6
  exact ae_graph hk.1 hw.1 (Q := fun x => x.1.Simple) (ae_of_ae_map measurable_fst.aemeasurable h6)

/-- The chart `ψ` read from the launch at `x₀` to the launch at `y₀`. -/
def rel (ψ : SphereMap) (x₀ y₀ : ℝ) : SphereMap := aff 1 (-y₀) ∘ ψ ∘ aff 1 x₀

theorem emb_rel {ψ : SphereMap} (hψ : Emb ψ) (x₀ y₀ : ℝ) : Emb (rel ψ x₀ y₀) :=
  (Emb.aff one_pos _).comp (hψ.comp (Emb.aff one_pos _))

theorem rel_view {ψ : SphereMap} {x₀ y₀ : ℝ} {K F : ℂ → ℂ} (hV : View ψ x₀ y₀ K F) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hi : 0 ≤ z.im) : rel ψ x₀ y₀ (pt (K z)) = pt (F z) := by
  show aff 1 (-y₀) (ψ (aff 1 x₀ (pt (K z)))) = _
  rw [N17_2Chart.aff_pt]
  have e : ((1 : ℝ) : ℂ) * K z + (x₀ : ℂ) = K z + (x₀ : ℂ) := by push_cast; ring
  rw [e, hV.rel z hz hi, N17_2Chart.aff_pt]
  congr 1
  push_cast
  ring

/-- A point of the closed half-plane in the window comes from the closed upper disc. -/
theorem upper_of_mem {F : ℂ → ℂ} (hF : Sym 1 F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (h : pt (F z) ∈ closure half) : ∃ y ∈ ball (0 : ℂ) 1, 0 ≤ y.im ∧ F y = F z := by
  refine ⟨z, hz, ?_, rfl⟩
  by_contra hi
  exact absurd (N1_1.mem_closure_half h) (not_le.2 (hF.down hz (not_le.1 hi)))

/-- **Steps in both directions identify the curves**, whichever of them stays in the window. -/
theorem eq_of_steps_iff {ψ : SphereMap} (hψ : Emb ψ) {x₀ y₀ : ℝ} {K F : ℂ → ℂ}
    (hV : View ψ x₀ y₀ K F) {c d : Curve} (hc : Line c) (hd : Line d)
    (hs : ∀ l, Step K F (rad 1 l) c d ∧ Step F K (rad 1 l) d c) :
    (c.Simple → InWin K c → d = c.map (rel ψ x₀ y₀)) ∧
      (d.Simple → InWin F d → d = c.map (rel ψ x₀ y₀)) := by
  set f := rel ψ x₀ y₀ with hfd
  have hf : Emb f := emb_rel hψ x₀ y₀
  have h0 : f (pt 0) = pt 0 := by
    have h := rel_view hV (mem_ball_self one_pos) (show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl)
    rwa [hV.src.zero, hV.tgt.zero] at h
  refine ⟨fun hcs hin => ?_, fun hds hin => ?_⟩
  · refine eq_of_steps hV.src hV.tgt (hf.cont.mono hc.sub) (hf.inj.mono hc.sub)
      (fun z hz hi _ => rel_view hV hz hi) hcs hd.inj hd.alive hin.1 ?_ (by rw [hd.zero, hc.zero, h0]) hs
    rcases hin.2 with h | h
    · left; rw [h, hf.inf]
    · exact Or.inr h
  · -- the inverse chart
    set S : Set Sph := closure half
    have hS : IsCompact S := isClosed_closure.isCompact
    set g : SphereMap := Function.invFunOn f S with hgd
    have hgf : ∀ p ∈ S, g (f p) = p := fun p hp => hf.inj.leftInvOn_invFunOn hp
    have hgc : ContinuousOn g (f '' S) := by
      refine continuousOn_iff_isClosed.2 fun t ht => ?_
      refine ⟨f '' (S ∩ t), ((hS.inter_right ht).image_of_continuousOn
        (hf.cont.mono inter_subset_left)).isClosed, ?_⟩
      ext p
      constructor
      · rintro ⟨h1, ⟨x, hx, rfl⟩⟩
        rw [mem_preimage, hgf x hx] at h1
        exact ⟨⟨x, ⟨hx, h1⟩, rfl⟩, x, hx, rfl⟩
      · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, h3⟩
        refine ⟨?_, h3⟩
        rw [mem_preimage, hgf x hx]
        exact hxt
    have hgi : InjOn g (f '' S) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      rw [hgf x hx, hgf y hy] at e
      rw [e]
    -- points of the second curve in the window come from the region
    have hpt : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → pt (F z) ∈ f '' S ∧ g (pt (F z)) = pt (K z) := by
      intro z hz hi
      have h1 : pt (K z) ∈ S := pt_mem_closed (hV.src.nonneg hz hi)
      rw [← rel_view hV hz hi]
      exact ⟨⟨_, h1, rfl⟩, hgf _ h1⟩
    have hsub : ∀ t ∈ I, d.run t ∈ f '' S := by
      intro t ht
      have hw : ∀ z ∈ ball (0 : ℂ) 1, d.run t = pt (F z) → d.run t ∈ f '' S := by
        intro z hz e
        have h1 : pt (F z) ∈ closure half := e ▸ hd.sub ⟨t, ht, rfl⟩
        obtain ⟨y, hy, hi, h2⟩ := upper_of_mem hV.tgt hz h1
        rw [e, ← h2]
        exact (hpt y hy hi).1
      rcases ht.2.lt_or_eq with h | h
      · obtain ⟨z, hz, e⟩ := hin.1 t ⟨ht.1, h⟩
        exact hw z hz e
      · rcases hin.2 with e | ⟨z, hz, e⟩
        · rw [h, e, ← hf.inf]
          exact ⟨pole, N17_2Chart.pole_mem, rfl⟩
        · exact hw z hz (by rw [h]; exact e)
    have hsub' : d.trace ⊆ f '' S := by
      rintro _ ⟨t, ht, rfl⟩
      exact hsub t ht
    have hg0 : g (pt 0) = pt 0 := by
      conv_lhs => rw [← h0]
      exact hgf _ (pt_mem_closed le_rfl)
    have hgp : g pole = pole := by
      conv_lhs => rw [← hf.inf]
      exact hgf _ N17_2Chart.pole_mem
    have he : c = d.map g := by
      refine eq_of_steps hV.tgt hV.src (hgc.mono hsub') (hgi.mono hsub')
        (fun z hz hi _ => (hpt z hz hi).2) hds hc.inj hc.alive hin.1 ?_
        (by rw [hd.zero, hc.zero, hg0]) fun l => ⟨(hs l).2, (hs l).1⟩
      rcases hin.2 with h | h
      · left; rw [h, hgp]
      · exact Or.inr h
    rw [he, N17_2Chart.map_map (hS.image_of_continuousOn hf.cont) hS hsub' hgc
      (by rintro _ ⟨x, hx, rfl⟩; rw [hgf x hx]; exact hx) hf.cont]
    have h2 : d.map (f ∘ g) = d.map id := N17_2Chart.map_congr hsub' (by
      rintro _ ⟨x, hx, rfl⟩
      show f (g (f x)) = f x
      rw [hgf x hx])
    rw [h2, N1_1.map_id]

end IGBlueprint.Lib.N7_4Fin
