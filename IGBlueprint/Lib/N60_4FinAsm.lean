import IGBlueprint.Lib.N60_4FinBan
import IGBlueprint.Lib.N60_4FinLap

/-!
# Node 60.4: the deterministic assembly (`statement_det`)

The old lift goes into the disc by `toModel`. There it is `Fresh`; so it has a band (`limitStep`), and this band is late the band of a comparison off a
neighbourhood of the end (`fillStep`, `tailStep`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen pre_of_ordered trace_closed walk_closed)
open IGBlueprint.Lib.N60_3Fin (Late)

variable {d : Fusion} {c : Candidate} {Z : BankPair} {χ : ℝ≥0 → ℝ}

/-- The facts on the path of the fusion. -/
structure Good (d : Fusion) : Prop where
  narrow : IGBlueprint.narrow d.K
  fused : Fused d
  fused' : N60_3Fin.Fused d
  turn : oneTurn d
  dense : ∀ a b : ℝ≥0, a < b → b ≤ Fusion.time d → ∃ t ∈ Ioo a b, ∃ c, represents c d.K d.w d.u d.g t ∧ Late d c t

/-- The clock of the old lift in the disc. -/
structure Mod (d : Fusion) (χ : ℝ≥0 → ℝ) (σ : ℝ → ℝ) : Prop where
  stops : Stops d χ
  seen : Seen (old d) ((old d).map toModel) toModel σ

theorem exists_mod (h : Good d) : ∃ χ σ, Mod d χ σ := by
  obtain ⟨χ, S⟩ := stopStep d h.fused
  obtain ⟨σ, hσ⟩ := exists_seen (c := old d) (Φ := toModel) toModel_cont.continuousOn toModel_inj.injOn
  exact ⟨χ, σ, S, hσ⟩

namespace Mod

variable {σ : ℝ → ℝ} (M : Mod d χ σ)
include M

theorem mem {t : ℝ≥0} (ht : t ≤ Fusion.time d) : χ t ∈ Icc (0 : ℝ) 1 :=
  ⟨M.stops.zero ▸ M.stops.mono (zero_le (a := t)), M.stops.one ▸ M.stops.mono ht⟩

theorem lt {t : ℝ≥0} (ht : t < Fusion.time d) : σ (χ t) < 1 := by
  rw [← M.seen.one]; exact M.seen.mono (M.mem ht.le) i1 (M.stops.lt t ht)

theorem mono {t t' : ℝ≥0} (h : t ≤ t') (h' : t' ≤ Fusion.time d) : σ (χ t) ≤ σ (χ t') :=
  M.seen.mono.monotoneOn (M.mem (h.trans h')) (M.mem h') (M.stops.mono h)

/-- Each value of the clock is taken. -/
theorem hit {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : ∃ t ≤ Fusion.time d, σ (χ t) = y := by
  have h1 : ContinuousOn (fun t => σ (χ t)) (Icc 0 (Fusion.time d)) := (M.seen.cont.comp M.stops.cont).continuousOn
  have h2 := intermediate_value_Icc (zero_le (a := Fusion.time d)) h1
  rw [M.stops.zero, M.stops.one, M.seen.zero, M.seen.one] at h2
  obtain ⟨t, ht, e⟩ := h2 hy
  exact ⟨t, ht.2, e⟩

theorem part {t : ℝ≥0} (ht : t ≤ Fusion.time d) :
    ((old d).map toModel).part 0 (σ (χ t)) = (coverTrace d.u ((Fusion.r d).arc t)).map toModel := by
  rw [M.stops.stop t ht, ← M.seen.part i0 (M.mem ht) (M.mem ht).1, M.seen.zero]

end Mod

variable {σ : ℝ → ℝ}

theorem lifts_model {X Y : Curve} (hX : X.liftsFrom d.u Y) (h0 : pt 0 ∉ X.trace) {K : ℝ} (hK : narrow K) {W : BankPair} (hW : W.encloses X) :
    (W.projected toModel).bandLaw K (X.map toModel) := (modelStep K X hK hX.2.2.1 h0).1 W hW

theorem stop_ne (h : Good d) (M : Mod d χ σ) {t : ℝ≥0} (ht : t ≤ Fusion.time d) : pt 0 ∉ (coverTrace d.u ((Fusion.r d).arc t)).trace := by
  obtain ⟨E, φ, L⟩ := exists_lg h.fused
  rw [M.stops.stop t ht, part_tr _ le_rfl (M.mem ht).1 (M.mem ht).2]
  exact fun hx => L.old_ne h.fused (image_mono (Icc_subset_Icc_right (M.mem ht).2) hx)

/-- The old lift in the disc is fresh. -/
theorem fresh (h : Good d) (M : Mod d χ σ) : Fresh d.K ((old d).map toModel) := by
  have hl := h.turn.1
  have hst : ((old d).map toModel).start = pt 1 := by rw [M.seen.start, hl.2.1, toModel_pole]
  refine ⟨by rw [hst]; exact one_disc, by rw [hst]; exact one_cdisc, ?_, ?_, fun a b ha hab hb => ?_⟩
  · rw [M.seen.trace, hst]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hp : x = pole
    · left; rw [hp, toModel_pole]
    · right; exact toModel_half (hl.2.2.1 hx) hp
  · have h1 := M.seen.times (z := (old d).finish) ⟨1, i1, rfl⟩
    rw [show (old d).times (old d).finish = {1} from h.turn.2.2.2.2.2.1, image_singleton, M.seen.one] at h1
    rw [M.seen.finish]; exact h1
  · obtain ⟨t₁, h1, e1⟩ := M.hit (y := a + (b - a) / 3) ⟨by linarith, by linarith⟩
    obtain ⟨t₂, h2, e2⟩ := M.hit (y := a + 2 * (b - a) / 3) ⟨by linarith, by linarith⟩
    have h12 : t₁ < t₂ := by
      by_contra hn
      have := M.mono (not_lt.1 hn) h1
      rw [e1, e2] at this; linarith
    obtain ⟨t, ht, c, -, hc⟩ := h.dense t₁ t₂ h12 h2
    have h3 := M.mono ht.1.le (ht.2.le.trans h2)
    have h4 := M.mono ht.2.le h2
    rw [e1] at h3
    rw [e2] at h4
    refine ⟨σ (χ t), ⟨by linarith, by linarith⟩, ?_⟩
    obtain ⟨W, hW⟩ := lifted h.fused hc
    have ht' := ht.2.le.trans h2
    refine ⟨W.projected toModel, ?_⟩
    rw [M.part ht']
    exact lifts_model (M.stops.lift t ht') (stop_ne h M ht') h.narrow hW.enc

/-- The opening is outside. -/
theorem zero_out {X : Curve} (hX : X.trace ⊆ closure half) (h0 : pt 0 ∉ X.trace) : pt 0 ∉ coverFill X.trace := by
  unfold coverFill
  refine fun hn => hn ?_
  have hc : IsPreconnected ((fun s : ℝ => north (-s)) '' Icc 0 1) := isPreconnected_Icc.image _
    (OnePoint.continuous_coe.comp_continuousOn (f := fun s : ℝ => ((-s : ℝ) : ℂ) * Complex.I) (by fun_prop))
  have hsub : (fun s : ℝ => north (-s)) '' Icc 0 1 ⊆ X.traceᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hx
    obtain ⟨w, hw, e⟩ := (N5_3Fin.closed_half_cases (hX hx)).resolve_left (OnePoint.coe_ne_infty _)
    have e' : ((-s : ℝ) : ℂ) * Complex.I = w := OnePoint.coe_injective e
    rw [← e'] at hw
    simp at hw
    obtain rfl : s = 0 := le_antisymm hw hs.1
    apply h0
    have : north (-0) = pt 0 := by unfold north; simp
    rw [← this]; exact hx
  refine hc.subset_connectedComponentIn (x := north (-1)) ⟨1, i1, rfl⟩ hsub ⟨0, i0, ?_⟩
  show north (-0) = pt 0
  unfold north; simp

/-- **The old lift has a band.** -/
theorem exists_shape (h : Good d) : ∃ Z, oldShape d Z := by
  obtain ⟨χ, σ, M⟩ := exists_mod h
  obtain ⟨E, φ, L⟩ := exists_lg h.fused
  have h0 := L.old_ne h.fused
  have hhalf : (old d).trace ⊆ closure half := h.turn.1.2.2.1
  obtain ⟨Z', hZ'⟩ := limitStep d.K _ h.narrow (fresh h M)
  have hZ := (modelStep d.K (old d) h.narrow hhalf h0).2 Z' hZ'
  refine ⟨Z'.projected ofModel, h.turn, hZ, fun s => ⟨(hZ.1.1 s).2.1, (hZ.1.1 s).2.2.trans h.turn.1.2.1⟩, fun x hx => ?_⟩
  refine (coverIn_cont h.fused.pos fun e => ?_).continuousWithinAt
  rw [hZ.2.1, e] at hx
  exact zero_out hhalf h0 hx

theorem suffix_map {X Y : Curve} {f : SphereMap} (hf : Continuous f) (hi : Function.Injective f) (h : X.suffixOf Y) : (X.map f).suffixOf (Y.map f) := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨τ, hτ⟩ := exists_seen (c := Y) (Φ := f) hf.continuousOn hi.injOn
  refine ⟨τ p, hτ.mem hp, ?_⟩
  have := hτ.part hp i1 hp.2
  rwa [hτ.one] at this

theorem model_back (X : Curve) : (X.map toModel).map ofModel = X := by
  rw [map_comp toModel_cont.continuousOn ofModel_cont.continuousOn]
  exact map_self fun x _ => of_to x

/-- **The late bands of comparisons agree with the band of the past off a neighbourhood of the end.** -/
theorem late_band (h : Good d) (hZ : oldShape d Z) (s : Side) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ t₀ < Fusion.time d, ∀ t ∈ Ioo t₀ (Fusion.time d), ∀ c W, represents c d.K d.w d.u d.g t → Lifted d c t W →
      ((Z s).part θ 1).suffixOf (W s) ∧ ∃ V, IsOpen V ∧ ((Z s).part θ 1).trace ⊆ V ∧ W.closed ∩ V = Z.closed ∩ V := by
  obtain ⟨χ, σ, M⟩ := exists_mod h
  obtain ⟨E, φ, L⟩ := exists_lg h.fused
  have hFr := fresh h M
  have hhalf : (old d).trace ⊆ closure half := h.turn.1.2.2.1
  have hZb := lifts_model h.turn.1 (L.old_ne h.fused) h.narrow hZ.2.1
  set X' := (old d).map toModel with hX'
  set A := Z s with hA
  have hAs : A.Simple := (hZ.2.1.1.1 s).1
  obtain ⟨ρ, hρ⟩ := exists_seen (c := A) (Φ := toModel) toModel_cont.continuousOn toModel_inj.injOn
  -- the compact tail and a neighbourhood of the end
  have hθI : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
  have hfin : X'.finish ∉ toModel '' (A.run '' Icc θ 1) := by
    rintro ⟨_, ⟨v, hv, rfl⟩, e⟩
    rw [M.seen.finish] at e
    have h1 : A.run v = A.run 0 := (toModel_inj e).trans (hZ.2.2.1 s).1.symm
    have := hAs ⟨hθ.1.le.trans hv.1, hv.2⟩ i0 h1
    linarith [hv.1, hθ.1]
  have hTc : IsClosed (toModel '' (A.run '' Icc θ 1)) := ((isCompact_Icc.image (run_cont A)).image toModel_cont).isClosed
  obtain ⟨B, hB, hBc, hBs⟩ := exists_mem_nhds_isClosed_subset (hTc.isOpen_compl.mem_nhds hfin)
  obtain ⟨O, hOB, hO, hfO⟩ := mem_nhds_iff.1 hB
  obtain ⟨σ₀, hσ₀, hrun, hfill⟩ := fillStep d.K X' hFr O hO hfO
  obtain ⟨t₀, ht₀, e₀⟩ := M.hit (y := (σ₀ + 1) / 2) ⟨by linarith [hσ₀.1], by linarith [hσ₀.2]⟩
  refine ⟨t₀, lt_of_le_of_ne ht₀ fun e => ?_, fun t ht c W hrep hW => ?_⟩
  · rw [e, M.stops.one, M.seen.one] at e₀; linarith [hσ₀.2]
  have hte := ht.2.le
  have hσt : σ (χ t) ∈ Ioo σ₀ 1 := ⟨by have := M.mono ht.1.le hte; rw [e₀] at this; linarith [hσ₀.2], M.lt ht.2⟩
  have hWb : (W.projected toModel).bandLaw d.K (X'.part 0 (σ (χ t))) := by
    rw [M.part hte]
    exact lifts_model (M.stops.lift t hte) (stop_ne h M hte) h.narrow hW.enc
  have hs0 : (0 : ℝ) ≤ σ (χ t) := hσ₀.1.trans hσt.1.le
  have hYtr : (X'.part 0 (σ (χ t))).trace = X'.run '' Icc 0 (σ (χ t)) := part_tr _ le_rfl hs0 hσt.2.le
  have hYX : (X'.part 0 (σ (χ t))).trace ⊆ X'.trace := by rw [hYtr]; exact image_mono (Icc_subset_Icc_right hσt.2.le)
  have hf1 := hfill _ hσt ⟨_, hWb⟩ 1 ⟨hσt.2.le, le_rfl⟩
  rw [part_all] at hf1
  have hf2 : planarFill (X'.part 0 (σ (χ t))).trace ⊆ planarFill X'.trace := compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 hYX))
  have hd1 : X'.trace \ B = (X'.part 0 (σ (χ t))).trace \ B := by
    refine Subset.antisymm ?_ (sdiff_subset_sdiff_left hYX)
    rintro _ ⟨⟨v, hv, rfl⟩, hvB⟩
    refine ⟨?_, hvB⟩
    rw [hYtr]
    refine ⟨v, ⟨hv.1, not_lt.1 fun hlt => hvB (hOB (hrun ⟨v, ⟨(hσt.1.trans hlt).le, hv.2⟩, rfl⟩))⟩, rfl⟩
  have hd2 : planarFill X'.trace \ B = planarFill (X'.part 0 (σ (χ t))).trace \ B :=
    Subset.antisymm (fun x hx => ⟨hf1 ⟨hx.1, fun hxO => hx.2 (hOB hxO)⟩, hx.2⟩) (sdiff_subset_sdiff_left hf2)
  constructor
  · have h1 := tailStep d.K X' _ _ _ B hFr.start hFr.sub ⟨_, ⟨hs0, hσt.2.le⟩, rfl⟩ hZb hWb hBc hd1 hd2 (by
      rw [part_finish]; exact hOB (hrun ⟨_, ⟨hσt.1.le, hσt.2.le⟩, rfl⟩)) s (ρ θ) ⟨hρ.zero ▸ hρ.mono i0 hθI hθ.1, hρ.one ▸ hρ.mono hθI i1 hθ.2⟩ (fun r hr hrB => by
        obtain ⟨v, hv, rfl⟩ := hρ.surj ⟨(hρ.mem hθI).1.trans hr.1, hr.2⟩
        refine hBs hrB ?_
        show (A.map toModel).run (ρ v) ∈ _
        rw [hρ.run v hv]
        exact ⟨_, ⟨v, ⟨(hρ.mono.le_iff_le hθI hv).1 hr.1, hv.2⟩, rfl⟩, rfl⟩)
    have h2 := hρ.part hθI i1 hθI.2
    rw [hρ.one] at h2
    have h3 : ((A.part θ 1).map toModel).suffixOf ((W s).map toModel) := by rw [← h2]; exact h1
    have h4 := suffix_map ofModel_cont ofModel_inj h3
    rwa [model_back, model_back] at h4
  · have hcl : ∀ {Q : BankPair} {Y : Curve}, Q.encloses Y → ∀ x, x ∈ Q.closed ↔ toModel x ∈ planarFill (Y.map toModel).trace := fun {Q Y} hQ x => by
      obtain ⟨τ, hτ⟩ := exists_seen (c := Y) (Φ := toModel) toModel_cont.continuousOn toModel_inj.injOn
      rw [hQ.2.1, ← fill_image, hτ.trace]
      constructor
      · rintro ⟨y, hy, rfl⟩; rwa [to_of]
      · exact fun hx => ⟨_, hx, of_to x⟩
    refine ⟨toModel ⁻¹' Bᶜ, hBc.isOpen_compl.preimage toModel_cont, ?_, ?_⟩
    · rw [part_tr A hθ.1.le hθ.2.le le_rfl]
      exact fun x hx hxB => hBs hxB ⟨x, hx, rfl⟩
    · ext x
      rw [mem_inter_iff, mem_inter_iff, hcl hW.enc, hcl hZ.2.1, ← M.part hte]
      have h5 := fun h : toModel x ∉ B => Set.ext_iff.1 hd2 (toModel x)
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨hf2 h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨((h5 h2).1 ⟨h1, h2⟩).1, h2⟩

/-- **60.4** for one sample. -/
theorem statement_det {L : Set Candidate} (h : Good d) {s : Side} {T : Curve} (hw : perimeterWord d s T)
    (hL : ∀ c ∈ L ∪ radialComparisons d.K d.w d.u, ∀ t < Fusion.time d, represents c d.K d.w d.u d.g t → Late d c t) :
    (∃ s I T, oldLap d s I T) ∧ lateSides d (L ∪ radialComparisons d.K d.w d.u) := by
  have hZ : oldShape d (oldBanks d) := Classical.epsilon_spec (exists_shape h)
  constructor
  · obtain ⟨I, T', e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := lapStep h.fused h.fused' hZ (fun s θ hθ => by
      obtain ⟨t₀, ht₀, h1⟩ := late_band h hZ s hθ
      exact ⟨t₀, ht₀, fun t ht c W hr hW => (h1 t ht c W hr hW).1⟩) hw fun c hc => hL c (Or.inr hc)
    exact ⟨s, I, T', hZ, by rw [e]; exact hw, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · intro s θ hθ
    obtain ⟨t₀, ht₀, h1⟩ := late_band h hZ s hθ
    filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht c hc hr
    obtain ⟨W, hW⟩ := lifted h.fused (hL c hc t ht.2 hr)
    obtain ⟨h2, h3⟩ := h1 t ht c W hr hW
    exact ⟨W, hW.enc, hW.proj, h2, h3⟩

end IGBlueprint.Lib.N60_4Fin
