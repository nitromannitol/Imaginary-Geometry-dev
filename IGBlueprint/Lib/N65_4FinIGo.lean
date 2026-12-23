import IGBlueprint.Lib.N65_4FinGo
import IGBlueprint.Lib.N65_4FinRay

/-!
# Node 65.4, `RideStep`: a curve which keeps the rays runs along them

`fol_upto`: `fol_go` with conditions up to one time only. `ride_on`: a curve which follows a ray of a family at the time `c`, and at each later time up to `U` follows
some ray of the family or keeps the common arcs, follows a ray at the time `U`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg Fol LocArc)

section Go

variable {x y : ℝ → ℂ} {B : Set ℝ} {s u U : ℝ} {σ τ : ℝ → ℝ}

/-- **A common arc goes on up to the time `U`** (`fol_go` with conditions on `[s, U]` only). -/
theorem fol_upto (hB : ∀ b ∈ B, ∀ a ≤ b, a ∈ B) (oB : IsOpen B) (ax : ∀ a ∈ Icc s U, LocArc x a) (ay : ∀ b ∈ B, LocArc y b)
    (stay : ∀ V ≤ U, ∃ M ∈ B, ∀ t ∈ B, M < t → y t ∉ x '' Icc s V)
    (keep : ∀ a ∈ Icc s U, ∀ b ∈ B, x a = y b → Co (neg x) (neg y) (-a) (-b) → Co x y a b)
    (h : Fol x y s u σ) (hsu : s < u) (hu : σ u ∈ B) (huU : u ≤ U) :
    ∃ τ, EqOn τ σ (Icc s u) ∧ Fol x y s U τ ∧ τ U ∈ B := by
  set S : Set ℝ := {v | v ∈ Icc u U ∧ ∃ τ, EqOn τ σ (Icc s u) ∧ Fol x y s v τ ∧ τ v ∈ B} with hS
  have hs0 : s ∈ Icc s u := ⟨le_rfl, hsu.le⟩
  have huS : u ∈ S := ⟨⟨le_rfl, huU⟩, σ, fun _ _ => rfl, h, hu⟩
  have hbd : BddAbove S := ⟨U, fun v hv => hv.1.2⟩
  set V := sSup S with hV
  have huV : u ≤ V := le_csSup hbd huS
  have hVU : V ≤ U := csSup_le ⟨u, huS⟩ fun v hv => hv.1.2
  have hVA : V ∈ Icc s U := ⟨hsu.le.trans huV, hVU⟩
  -- the value of the match is the same for all long enough arcs
  have hloc : ∀ {v τ}, Fol x y s v τ → τ v ∈ B → ∀ r ∈ Icc s v, τ r ∈ B ∧ LocArc y (τ r) := fun hf hb r hr => by
    have := hB _ hb _ (hf.maps hr).2
    exact ⟨this, ay _ this⟩
  have hV1 : V ∈ S := by
    rcases huV.eq_or_lt with e | hlt
    · exact e ▸ huS
    have hdn : ∀ q ∈ Ico u V, q ∈ S := fun q hq => by
      obtain ⟨v, ⟨hv, τ, h1, h2, h3⟩, hqv⟩ := exists_lt_of_lt_csSup ⟨u, huS⟩ hq.2
      exact ⟨⟨hq.1, hq.2.le.trans hVU⟩, τ, h1, h2.mono' le_rfl hqv.le, (hloc h2 h3 q ⟨hsu.le.trans hq.1, hqv.le⟩).1⟩
    choose! T hT using fun q (hq : q ∈ Ico u V) => (hdn q hq).2
    let ρ : ℝ → ℝ := fun r => if r ≤ u then σ r else T r r
    have key : ∀ q ∈ Ico u V, EqOn ρ (T q) (Icc s q) := fun q hq r hr => by
      show (if r ≤ u then σ r else T r r) = _
      split_ifs with h1
      · exact ((hT q hq).1 ⟨hr.1, h1⟩).symm
      · have hr' : r ∈ Ico u V := ⟨(not_le.1 h1).le, hr.2.trans_lt hq.2⟩
        refine fol_unique (fun p hp => (hloc (hT r hr').2.1 (hT r hr').2.2 p hp).2) (hT r hr').2.1 ((hT q hq).2.1.mono' le_rfl hr.2) ?_ ⟨hr.1, le_rfl⟩
        rw [(hT r hr').1 hs0, (hT q hq).1 hs0]
    obtain ⟨M, hM, hst⟩ := stay V hVU
    obtain ⟨T', hT', hf⟩ := fol_lim (σ := ρ) hB ay (ax V hVA) hM hst (hsu.trans hlt) fun q hq => by
      have h1 : max q u ∈ Ico u V := ⟨le_max_right _ _, max_lt hq.2 hlt⟩
      refine ⟨fol_congr ((hT _ h1).2.1.mono' le_rfl (le_max_left _ _)) ((key _ h1).mono (Icc_subset_Icc le_rfl (le_max_left _ _))), ?_⟩
      rw [key _ h1 ⟨hq.1, le_max_left _ _⟩]
      exact (hloc (hT _ h1).2.1 (hT _ h1).2.2 q ⟨hq.1, le_max_left _ _⟩).1
    refine ⟨⟨huV, hVU⟩, _, fun r hr => ?_, hf, by rwa [Function.update_self]⟩
    rw [Function.update_of_ne (hr.2.trans_lt hlt).ne]
    exact ite_eq_left hr.2
  obtain ⟨-, τ, h1, h2, h3⟩ := hV1
  rcases hVU.eq_or_lt with e | hlt
  · exact ⟨τ, h1, e ▸ h2, e ▸ h3⟩
  -- the common arc ends before `U`: it goes on
  exfalso
  have hsV : s < V := hsu.trans_le huV
  have hc : Co (neg x) (neg y) (-V) (-τ V) := ⟨-s, by linarith, fun r => -τ (-r), by simp, N28_4Fin.fol_neg h2⟩
  obtain ⟨v, hv, ρ, hρ, hf⟩ := keep V hVA _ h3 (h2.pos V ⟨hsV.le, le_rfl⟩).symm hc
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 oB _ h3
  obtain ⟨v', hv', a1, a2⟩ := hf.short hv (ε := min (ε / 2) (U - V)) (lt_min (by linarith) (by linarith))
  have hf' := hf.mono' le_rfl hv'.2
  have h4 : ρ v' ∈ B := by
    refine hb (Metric.mem_ball.2 ?_)
    have h5 := (hf'.maps (r := v') ⟨hv'.1.le, le_rfl⟩).1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (ε / 2) (U - V)]
  refine absurd (le_csSup hbd (show v' ∈ S from ⟨⟨huV.trans hv'.1.le, by linarith [min_le_right (ε / 2) (U - V)]⟩,
    _, fun r hr => ?_, N28_4Fin.Fol.glue h2 hf' hsV.le hv'.1.le hρ.symm, ?_⟩)) (not_le.2 hv'.1)
  · show (if r ≤ V then τ r else ρ r) = σ r
    rw [ite_eq_left (hr.2.trans huV)]; exact h1 hr
  · show (if v' ≤ V then τ v' else ρ v') ∈ B
    rw [ite_eq_right (not_le.2 hv'.1)]; exact h4

end Go

section On

variable {ι : Type} {x : ℝ → ℂ} {y : ι → ℝ → ℂ} {B : ι → Set ℝ} {c U : ℝ}

/-- **A curve which keeps the rays runs along them.** -/
theorem ride_on (hB : ∀ i, ∀ b ∈ B i, ∀ a ≤ b, a ∈ B i) (oB : ∀ i, IsOpen (B i)) (ay : ∀ i, ∀ b ∈ B i, LocArc (y i) b)
    (hE : ∀ i, ∀ V ≤ U, ∃ M ∈ B i, ∀ t ∈ B i, M < t → y i t ∉ x '' Icc c V) (ax : ∀ a ∈ Icc c U, LocArc x a)
    (hk : ∀ i j, ∀ a ∈ B i, ∀ b ∈ B j, y i a = y j b → Co (neg (y i)) (neg (y j)) (-a) (-b) → Co (y i) (y j) a b)
    (h0 : ∃ i, ∃ t ∈ B i, Germ x (y i) c t)
    (hx : ∀ a ∈ Ioc c U, (∃ i, ∃ t ∈ B i, Germ x (y i) a t) ∨ ∀ i, ∀ t ∈ B i, x a = y i t → Co (neg x) (neg (y i)) (-a) (-t) → Co x (y i) a t)
    (hcU : c ≤ U) : ∃ i, ∃ t ∈ B i, Germ x (y i) U t := by
  rcases hcU.eq_or_lt with rfl | hlt
  · exact h0
  obtain ⟨i, t, ht, g0⟩ := h0
  have keep : ∀ a ∈ Icc c U, ∀ b ∈ B i, x a = y i b → Co (neg x) (neg (y i)) (-a) (-b) → Co x (y i) a b := by
    intro a ha b hb e hc
    have h1 : (∃ j, ∃ t ∈ B j, Germ x (y j) a t) → Co x (y i) a b := by
      rintro ⟨j, t', ht', g⟩
      exact g.co.trans (hk j i t' ht' b hb (g.pos.trans e) (g.co_neg.symm.trans hc))
    rcases ha.1.eq_or_lt with rfl | h
    · exact h1 ⟨i, t, ht, g0⟩
    · exact (hx a ⟨h, ha.2⟩).elim h1 fun h2 => h2 i b hb e hc
  obtain ⟨u, hu, σ, rfl, hσ⟩ := g0.co
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (oB i) _ ht
  obtain ⟨u', hu', a1, a2⟩ := hσ.short hu (ε := min (δ / 2) (U - c)) (lt_min (by linarith) (by linarith))
  have hσ' := hσ.mono' le_rfl hu'.2
  have h4 : σ u' ∈ B i := by
    refine hb (Metric.mem_ball.2 ?_)
    have h5 := (hσ'.maps (r := u') ⟨hu'.1.le, le_rfl⟩).1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (δ / 2) (U - c)]
  obtain ⟨τ, h1, h2, h3⟩ := fol_upto (hB i) (oB i) ax (ay i) (hE i) keep hσ' hu'.1 h4 (by linarith [min_le_right (δ / 2) (U - c)])
  have hin : Co (neg x) (neg (y i)) (-U) (-τ U) := ⟨-c, by linarith, fun r => -τ (-r), by simp, N28_4Fin.fol_neg h2⟩
  obtain ⟨v, hv, ρ, hρ, hf⟩ := keep U ⟨hlt.le, le_rfl⟩ _ h3 (h2.pos U ⟨hlt.le, le_rfl⟩).symm hin
  have h5 := N28_4Fin.Fol.glue h2 hf hlt.le hv.le hρ.symm
  refine ⟨i, τ U, h3, ?_⟩
  have h6 := N28_4Fin.germ_of_fol h5 (s := U) ⟨hlt, hv⟩
  simpa using h6

end On

end IGBlueprint.Lib.N65_4Fin
