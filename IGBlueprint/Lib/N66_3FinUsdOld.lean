import IGBlueprint.Lib.N60_4FinAsm

/-!
# Node 66.3, used part: the cover is injective on the old band off its end

`late_closed`: a point of the old band other than its end is in each late lifted band (`fillStep` of 60.4). `old_inj`: the cover is injective on a lifted band,
so it is injective on the old band off its end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen)
open IGBlueprint.Candidate (represents)
open IGBlueprint.Lib.N60_4Fin

variable {d : Fusion} {Z : BankPair}

/-- **A point of the old band other than its end is in each late lifted band.** -/
theorem late_closed (h : N60_4Fin.Good d) (hZ : oldShape d Z) {x : Sph} (hx : x ∈ Z.closed) (hne : x ≠ rPlus d) :
    ∃ t₀ < Fusion.time d, ∀ t ∈ Ioo t₀ (Fusion.time d), ∀ c W, Lifted d c t W → x ∈ W.closed := by
  obtain ⟨χ, σ, M⟩ := exists_mod h
  obtain ⟨E, φ, L⟩ := exists_lg h.fused
  have hFr := fresh h M
  set X' := (old d).map toModel with hX'
  have hfin : (old d).finish = rPlus d := ((hZ.2.1.1.1 .left).2.1).symm.trans (hZ.2.2.1 .left).1
  have hfO : X'.finish ∈ ({toModel x}ᶜ : Set Sph) := fun e => by
    rw [mem_singleton_iff, M.seen.finish] at e
    exact hne ((toModel_inj e).symm.trans hfin)
  obtain ⟨σ₀, hσ₀, hrun, hfill⟩ := fillStep d.K X' hFr _ isOpen_compl_singleton hfO
  obtain ⟨t₀, ht₀, e₀⟩ := M.hit (y := (σ₀ + 1) / 2) ⟨by linarith [hσ₀.1], by linarith [hσ₀.2]⟩
  refine ⟨t₀, lt_of_le_of_ne ht₀ fun e => ?_, fun t ht c W hW => ?_⟩
  · rw [e, M.stops.one, M.seen.one] at e₀; linarith [hσ₀.2]
  have hte := ht.2.le
  have hσt : σ (χ t) ∈ Ioo σ₀ 1 := ⟨by have := M.mono ht.1.le hte; rw [e₀] at this; linarith [hσ₀.2], M.lt ht.2⟩
  have hWb : (W.projected toModel).bandLaw d.K (X'.part 0 (σ (χ t))) := by
    rw [M.part hte]
    exact lifts_model (M.stops.lift t hte) (stop_ne h M hte) h.narrow hW.enc
  have hf1 := hfill _ hσt ⟨_, hWb⟩ 1 ⟨hσt.2.le, le_rfl⟩
  rw [part_all] at hf1
  have hcl : ∀ {Q : BankPair} {Y : Curve}, Q.encloses Y → ∀ x, x ∈ Q.closed ↔ toModel x ∈ planarFill (Y.map toModel).trace := fun {Q Y} hQ x => by
    obtain ⟨τ, hτ⟩ := exists_seen (c := Y) (Φ := toModel) toModel_cont.continuousOn toModel_inj.injOn
    rw [hQ.2.1, ← fill_image, hτ.trace]
    constructor
    · rintro ⟨y, hy, rfl⟩; rwa [to_of]
    · exact fun hx => ⟨_, hx, of_to x⟩
  rw [hcl hW.enc, ← M.part hte]
  exact hf1 ⟨(hcl hZ.2.1 x).1 hx, fun h1 => h1 rfl⟩

/-- **The cover is injective on the old band off its end.** -/
theorem old_inj (h : N60_4Fin.Good d) (hZ : oldShape d Z) {a b : Sph} (ha : a ∈ Z.closed) (hb : b ∈ Z.closed) (ha' : a ≠ rPlus d) (hb' : b ≠ rPlus d)
    (e : coverDisk d.u a = coverDisk d.u b) : a = b := by
  obtain ⟨t₁, h1, k1⟩ := late_closed h hZ ha ha'
  obtain ⟨t₂, h2, k2⟩ := late_closed h hZ hb hb'
  obtain ⟨t, ht, c, -, hc⟩ := h.dense (max t₁ t₂) (Fusion.time d) (max_lt h1 h2) le_rfl
  obtain ⟨W, hW⟩ := lifted h.fused hc
  exact hW.inj (k1 t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩ c W hW) (k2 t ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩ c W hW) e

end IGBlueprint.Lib.N66_3Fin
