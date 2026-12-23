import IGBlueprint.Lib.N44_2FinTarDet

/-!
# Node 44.2, `TargetStep`: the projection to each target

`Setup.det`: under the hypotheses `Setup` the curve `β` is the projection of `a` to `v`. The proof is that of 36.2 (`N36_2FinTarMain`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N44_2Fin.Tar

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past Prj Sv Cell isClosed_past past_mono mem_past exists_cell sv_anti sv_empty first_facts cell_of_nonempty)

local notation "I" => unitInterval

variable {ι : Type} {a β : Curve} {y : ι → Sph} {b : ι → Curve} {v : Sph} {Qy : ι → ℝ → ℝ} {σ σ' : ι → ℝ}

/-- **The curve `β` is the projection of `a` to `v`.** -/
theorem Setup.det (h : Setup a β y b v Qy σ σ') : ∃ Q, Prj a β v (a.firstTime {v}) Q := by
  obtain ⟨p1, p2, p3, p4⟩ := first_facts (h.tr ▸ h.vm : v ∈ a.trace) (fun e => h.v0 (e.trans h.st))
  set τ := a.firstTime {v} with hτ
  have hn : ∀ t, 0 ≤ t → t < τ → v ∉ Past a t := by
    rintro t - ht ⟨s, hs, e⟩
    exact p4 s hs.1 (hs.2.trans_lt ht) e
  have ex : ∀ t, ∃ ρ, (0 ≤ t → t < τ → ρ ∈ I ∧ v ∉ Past β ρ ∧ Sv (Past a t) v = Sv (Past β ρ) v ∧
      ∃ i, t ∈ Icc 0 (a.firstTime {y i}) ∧ Sv (Past a t) (y i) = Sv (Past a t) v ∧
        β.run ρ = (b i).run (Qy i t)) ∧ (¬ t < τ → ρ = 1) := by
    intro t
    by_cases ht : 0 ≤ t ∧ t < τ
    · obtain ⟨ρ, h1, h2, h3, i, -, -, h4⟩ := h.time ht.1 (hn t ht.1 ht.2)
      exact ⟨ρ, fun _ _ => ⟨h1, h2, h3, i, h4⟩, fun h' => absurd ht.2 h'⟩
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ ht, fun _ => rfl⟩
  choose Q hQ hQ1 using ex
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hQτ : Q τ = 1 := hQ1 τ (lt_irrefl _)
  have hv1 : v ∈ Past β 1 := ⟨1, h1I, h.one⟩
  have hvτ : v ∈ Past a τ := ⟨τ, ⟨p1.le, le_rfl⟩, p3⟩
  have hsv : ∀ t ∈ Icc 0 τ, Sv (Past a t) v = Sv (Past β (Q t)) v := by
    intro t ht
    rcases ht.2.lt_or_eq with h1 | h1
    · exact (hQ t ht.1 h1).2.2.1
    · rw [h1, hQτ, sv_empty hv1, sv_empty hvτ]
  have hne : ∀ t, 0 ≤ t → t < τ → (Sv (Past a t) v).Nonempty := fun t h0 h1 =>
    (exists_cell (isClosed_past a t) h.vm (hn t h0 h1)).nonempty
  have hinj : ∀ t ∈ Icc 0 τ, ∀ u ∈ Icc 0 τ, Q t = Q u ↔ Sv (Past a t) v = Sv (Past a u) v := by
    intro t ht u hu
    constructor
    · intro e; rw [hsv t ht, hsv u hu, e]
    · intro e
      rcases ht.2.lt_or_eq with h1 | h1 <;> rcases hu.2.lt_or_eq with h2 | h2
      · refine h.injβ (hQ t ht.1 h1).1 (hQ u hu.1 h2).1 (hQ t ht.1 h1).2.1 (hQ u hu.1 h2).2.1 ?_
        rw [← hsv t ht, ← hsv u hu, e]
      · have := hne t ht.1 h1
        rw [e, h2, sv_empty hvτ] at this
        exact absurd this not_nonempty_empty
      · have := hne u hu.1 h2
        rw [← e, h1, sv_empty hvτ] at this
        exact absurd this not_nonempty_empty
      · rw [h1, h2]
  have hmaps : ∀ t ∈ Icc 0 τ, Q t ∈ I := fun t ht => by
    rcases ht.2.lt_or_eq with h1 | h1
    · exact (hQ t ht.1 h1).1
    · rw [h1, hQτ]; exact h1I
  have hmono : MonotoneOn Q (Icc 0 τ) := by
    intro t ht u hu htu
    by_contra hlt
    rw [not_le] at hlt
    have e1 : Sv (Past a u) v ⊆ Sv (Past a t) v := sv_anti (isClosed_past _ _) (isClosed_past _ _) (past_mono a htu) h.vm
    have e2 : Sv (Past β (Q t)) v ⊆ Sv (Past β (Q u)) v :=
      sv_anti (isClosed_past _ _) (isClosed_past _ _) (past_mono β hlt.le) h.vm
    rw [← hsv t ht, ← hsv u hu] at e2
    exact hlt.ne' ((hinj t ht u hu).2 (Subset.antisymm e2 e1))
  have hsurj : ∀ ρ ∈ I, ∃ t ∈ Icc 0 τ, Q t = ρ := by
    intro ρ hρ
    rcases hρ.2.lt_or_eq with h1 | rfl
    swap
    · exact ⟨τ, ⟨p1.le, le_rfl⟩, hQτ⟩
    have hvρ := h.not_mem h1
    have hc := h.cellβ hvρ
    obtain ⟨i, hy, hy'⟩ := h.pickβ hρ hvρ
    obtain ⟨-, -, -, t, ht, -, e⟩ := h.read hρ hvρ hy hy'
    have P := h.prj i
    have htI : t ∈ I := ⟨ht.1, ht.2.trans P.le⟩
    have hct : Cell (Past a t) (y i) (Sv (Past a t) (y i)) :=
      cell_of_nonempty (isClosed_past _ _) (h.sub i) (by rw [e]; exact hc.nonempty)
    have hvt : v ∉ Past a t := h.not_yet htI hc fun p hp hpV => by
      rw [← e] at hpV; exact (hct.sub hpV).2 hp
    have htτ : t < τ := by
      by_contra h'
      exact hvt (by have := mem_past a p1.le (not_lt.1 h'); rwa [p3] at this)
    have htc : t ∈ Icc 0 τ := ⟨ht.1, htτ.le⟩
    have hs : Sv (Past a t) v = Sv (Past β ρ) v := by
      rw [← e]
      exact hct.eq_of (isClosed_past _ _) h.vm hvt (by rw [e]; exact hc.mem_closure)
    refine ⟨t, htc, h.injβ (hQ t ht.1 htτ).1 hρ (hQ t ht.1 htτ).2.1 hvρ ?_⟩
    rw [← hsv t htc, hs]
  refine ⟨Q, p1, p2.2, p3, p4, h.one, hmono, ?_, ?_, hsv, ?_, hinj⟩
  · set F : Icc 0 τ → I := fun t => ⟨Q t, hmaps t t.2⟩ with hF
    have h1 : Monotone F := fun s t hst => hmono s.2 t.2 hst
    have h2 : Function.Surjective F := fun ρ => by
      obtain ⟨t, ht, e⟩ := hsurj ρ ρ.2
      exact ⟨⟨t, ht⟩, Subtype.ext e⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp (h1.continuous_of_surjective h2)
  · refine Subset.antisymm ?_ hsurj
    rintro _ ⟨t, ht, rfl⟩; exact hmaps t ht
  · intro t ht hfl
    rcases ht.2.lt_or_eq with h1 | h1
    swap
    · rw [h1, hQτ, p3, h.one]
    obtain ⟨-, -, -, i, hty, e, er⟩ := hQ t ht.1 h1
    rw [er]
    have P := h.prj i
    have hvt := hn t ht.1 h1
    have hc := exists_cell (isClosed_past a t) h.vm hvt
    refine P.run t hty fun s hs u hu hst htu hq => ?_
    have e1 := (P.inj s hs u hu).1 hq
    have e2 : Sv (Past a t) (y i) ⊆ Sv (Past a s) (y i) :=
      sv_anti (isClosed_past _ _) (isClosed_past _ _) (past_mono a hst.le) (h.sub i)
    have e3 : Sv (Past a u) (y i) ⊆ Sv (Past a t) (y i) :=
      sv_anti (isClosed_past _ _) (isClosed_past _ _) (past_mono a htu.le) (h.sub i)
    have es : Sv (Past a s) (y i) = Sv (Past a t) v := by rw [← e]; exact Subset.antisymm (e1 ▸ e3) e2
    have eu : Sv (Past a u) (y i) = Sv (Past a t) v := by rw [← e1, es]
    have cs : Cell (Past a s) (y i) (Sv (Past a s) (y i)) :=
      cell_of_nonempty (isClosed_past _ _) (h.sub i) (by rw [es]; exact hc.nonempty)
    have cu : Cell (Past a u) (y i) (Sv (Past a u) (y i)) :=
      cell_of_nonempty (isClosed_past _ _) (h.sub i) (by rw [eu]; exact hc.nonempty)
    have hvu : v ∉ Past a u := h.not_yet ⟨hu.1, hu.2.trans P.le⟩ hc fun p hp hpV => by
      rw [← eu] at hpV; exact (cu.sub hpV).2 hp
    have huτ : u < τ := by
      by_contra h'
      exact hvu (by have := mem_past a p1.le (not_lt.1 h'); rwa [p3] at this)
    have hvs : v ∉ Past a s := fun h' => hvt (past_mono a hst.le h')
    refine hfl s ⟨hs.1, hst.le.trans ht.2⟩ u ⟨hu.1, huτ.le⟩ hst htu ((hinj s ⟨hs.1, hst.le.trans ht.2⟩ u ⟨hu.1, huτ.le⟩).2 ?_)
    rw [cs.eq_of (isClosed_past _ _) h.vm hvs (by rw [es]; exact hc.mem_closure),
      cu.eq_of (isClosed_past _ _) h.vm hvu (by rw [eu]; exact hc.mem_closure), es, eu]

end IGBlueprint.Lib.N44_2Fin.Tar
