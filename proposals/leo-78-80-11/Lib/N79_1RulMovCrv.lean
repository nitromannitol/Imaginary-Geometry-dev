import IGBlueprint.Lib.N79_1RulMovPts
import IGBlueprint.Lib.N79_1RulCht
import IGBlueprint.Lib.N79_1RulFst
import IGBlueprint.Lib.N79_1PosIdn
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N38_1FinDn

/-!
# Step 1b of 79.1, `MoveStep`: curves

`agree_or`: two curves which begin together and go on together from each common point: one is an initial piece of the other.
`graph_of_lines`: a landing path is a graph if the lines up to high levels are initial pieces of it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulMov

open IGBlueprint N79_1Rul
open IGBlueprint.Lib.N79_1Pos (Common Further run_common part_of_run isOpen_left)
open IGBlueprint.Lib.N60_4Fin (sub_part part_all join_split join_adj part_start part_finish part_tr run_cont)

theorem i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
theorem i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- **Agreement without a condition on the ends.** -/
theorem agree_or {A G : Curve} (hG : G.Simple) (h0 : Further A G 0 0)
    (hs : ∀ t u, 0 < t → 0 < u → Common A G t u → Further A G t u) :
    (∃ c ∈ Ioc (0 : ℝ) 1, A = G.part 0 c) ∨ ∃ c ∈ Ioc (0 : ℝ) 1, G = A.part 0 c := by
  obtain ⟨t₀, ht₀, u₀, hu₀, h₀⟩ := h0
  have ht0 : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le, ht₀.2⟩
  have hu0 : u₀ ∈ Icc (0 : ℝ) 1 := ⟨hu₀.1.le, hu₀.2⟩
  set c := u₀ / t₀ with hc
  have hcp : 0 < c := div_pos hu₀.1 ht₀.1
  have ratio : ∀ t' ∈ Icc t₀ 1, ∀ u' ∈ Icc (0 : ℝ) 1, A.part 0 t' = G.part 0 u' → u' = c * t' := by
    intro t' ht' u' hu' h
    have htp : 0 < t' := ht₀.1.trans_le ht'.1
    have hq : t₀ / t' ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht0.1 htp.le, (div_le_one htp).2 ht'.1⟩
    have h1 := run_common ⟨htp.le, ht'.2⟩ hu' h hq
    rw [mul_div_cancel₀ _ htp.ne'] at h1
    have h2 := run_common ht0 hu0 h₀ (s := 1) ⟨zero_le_one, le_rfl⟩
    rw [mul_one, mul_one] at h2
    have h3 := hG hu0 ⟨mul_nonneg hu'.1 hq.1, (mul_le_mul hu'.2 hq.2 hq.1 zero_le_one).trans_eq (one_mul 1)⟩ (h2.symm.trans h1)
    have h4 := ht₀.1.ne'
    rw [hc, h3]; field_simp
  set S : Set ℝ := {t | t ∈ Icc t₀ 1 ∧ c * t ≤ 1 ∧ ∀ s ∈ Icc (0 : ℝ) t, A.run s = G.run (c * s)} with hS
  have mk : ∀ t' ∈ Icc t₀ 1, ∀ u' ∈ Icc (0 : ℝ) 1, A.part 0 t' = G.part 0 u' → t' ∈ S := by
    intro t' ht' u' hu' h
    have htp : 0 < t' := ht₀.1.trans_le ht'.1
    have e := ratio t' ht' u' hu' h
    refine ⟨ht', e ▸ hu'.2, fun s hs' => ?_⟩
    have := run_common ⟨htp.le, ht'.2⟩ hu' h (s := s / t') ⟨div_nonneg hs'.1 htp.le, (div_le_one htp).2 hs'.2⟩
    rw [mul_div_cancel₀ _ htp.ne', e] at this
    rw [this]; congr 1; field_simp
  have hne : t₀ ∈ S := mk t₀ ⟨le_rfl, ht₀.2⟩ u₀ hu0 h₀
  have hbd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  set τ := sSup S with hτ
  have hτ1 : τ ∈ Icc t₀ 1 := ⟨le_csSup hbd hne, csSup_le ⟨_, hne⟩ fun t ht => ht.1.2⟩
  have hτp : 0 < τ := ht₀.1.trans_le hτ1.1
  have hlt : ∀ s ∈ Ico (0 : ℝ) τ, A.run s = G.run (c * s) := by
    intro s hs'
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup ⟨_, hne⟩ hs'.2
    exact ht.2.2 s ⟨hs'.1, hst.le⟩
  have hcτ : c * τ ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hcp]
    exact csSup_le ⟨_, hne⟩ fun t ht => by rw [le_div_iff₀ hcp, mul_comm]; exact ht.2.1
  have hτS : A.run τ = G.run (c * τ) := by
    have hcl : IsClosed {s : ℝ | A.run s = G.run (c * s)} :=
      isClosed_eq (run_cont A) ((run_cont G).comp (continuous_const.mul continuous_id))
    have : τ ∈ closure (Ico (0 : ℝ) τ) := by rw [closure_Ico hτp.ne]; exact ⟨hτp.le, le_rfl⟩
    exact hcl.closure_subset_iff.2 (fun s hs' => hlt s hs') this
  have hall : ∀ s ∈ Icc (0 : ℝ) τ, A.run s = G.run (c * s) := fun s hs' => by
    rcases hs'.2.eq_or_lt with e | e
    · rw [e]; exact hτS
    · exact hlt s ⟨hs'.1, e⟩
  have hpart := part_of_run hτp.le hall
  rcases hτ1.2.eq_or_lt with e1 | e1
  · left
    refine ⟨c * τ, ⟨mul_pos hcp hτp, hcτ⟩, ?_⟩
    rw [← hpart, e1, part_all]
  · rcases hcτ.eq_or_lt with e2 | e2
    · right
      refine ⟨τ, ⟨hτp, hτ1.2⟩, ?_⟩
      rw [hpart, e2, part_all]
    · exfalso
      obtain ⟨t', ht', u', hu', h'⟩ := hs τ (c * τ) hτp (mul_pos hcp hτp) ⟨⟨hτp.le, e1⟩, ⟨(mul_pos hcp hτp).le, e2⟩, hpart⟩
      have := le_csSup hbd (mk t' ⟨hτ1.1.trans ht'.1.le, ht'.2⟩ u' ⟨(mul_pos hcp hτp).le.trans hu'.1.le, hu'.2⟩ h')
      exact absurd ht'.1 (not_lt.2 this)

/-- An initial piece of a tail is a middle piece. -/
theorem tail_part (L : Curve) {f c : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    ∃ b ∈ Icc f 1, (L.part f 1).part 0 c = L.part f b := by
  obtain ⟨κ, k0, -, ks, -, hk⟩ := sub_part L f 1
  obtain ⟨a, ha, rfl⟩ := ks hc
  refine ⟨f + (1 - f) * a, ⟨by nlinarith [hf.2, ha.1], by nlinarith [hf.2, ha.2]⟩, ?_⟩
  have := hk 0 a le_rfl ha.1 ha.2
  rw [k0] at this
  rw [this]; congr 1; ring

theorem first_eq {L : Curve} (hL : L.Simple) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : L.firstTime {L.run t} = t := by
  obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec (c := L) (z := L.run t) ⟨t, ht, rfl⟩
  exact hL h1 ht h2

/-- **One disk with an exit.** If the rest of the line and the chord agree and the line visits the exit later, the chord is the piece. -/
theorem piece_of_agree {D : Chamber} {L G : Curve} (hL : L.Simple) (hG : G.Simple) (hGf : G.finish = D.leave)
    (hl : D.leave ∈ L.trace) (hfl : D.first L < D.last L)
    (h : (∃ c ∈ Ioc (0 : ℝ) 1, onward D L = G.part 0 c) ∨ ∃ c ∈ Ioc (0 : ℝ) 1, G = (onward D L).part 0 c) : D.piece L = G := by
  have hf : D.first L ∈ Icc (0 : ℝ) 1 := N15_3G1Cut.firstTime_mem L _
  obtain ⟨hl1, hl2⟩ := N17_2Step.firstTime_spec hl
  have key : ∃ c ∈ Ioc (0 : ℝ) 1, G = (onward D L).part 0 c := by
    refine h.elim (fun ⟨c, hc, e⟩ => ?_) id
    have h1 : D.leave ∈ (onward D L).trace := by
      unfold onward
      rw [part_tr L hf.1 hf.2 le_rfl]
      exact ⟨_, ⟨hfl.le, hl1.2⟩, hl2⟩
    rw [e, part_tr G le_rfl hc.1.le hc.2, ← hGf] at h1
    obtain ⟨s, hs, h2⟩ := h1
    have h3 := hG ⟨hs.1, hs.2.trans hc.2⟩ i1 h2
    have h4 : c = 1 := le_antisymm hc.2 (h3 ▸ hs.2)
    refine ⟨1, ⟨one_pos, le_rfl⟩, ?_⟩
    rw [part_all, e, h4, part_all]
  obtain ⟨c, hc, e⟩ := key
  obtain ⟨b, hb, e'⟩ := tail_part L hf ⟨hc.1.le, hc.2⟩
  have h5 : G = L.part (D.first L) b := e.trans e'
  have h6 : L.run b = D.leave := by rw [← hGf, h5, part_finish]
  have h7 : D.last L = b := hL hl1 ⟨hf.1.trans hb.1, hb.2⟩ (hl2.trans h6.symm)
  rw [h5, ← h7]; rfl

/-- **A landing path is a graph** if the lines up to all high levels are initial pieces of it. -/
theorem graph_of_lines {p : PairParameters} {I : AnnularCut} {j : Bool} {G : Curve} {h : Fld I.window} (h0 : G.start = I.start j)
    (h1 : G.finish ∈ I.oneEdge) (hr : ∀ t ∈ Ico (0 : ℝ) 1, ∃ w : ℂ, G.run t = pt w ∧ 0 ≤ w.re ∧ w.re < I.modulus) {N : ℕ}
    (hl : ∀ n : ℕ, N ≤ n → ∃ A, I.lineBefore p h j A ∧ (∃ w, A.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1)) ∧
      ∃ c ∈ Ioo (0 : ℝ) 1, A = G.part 0 c) : I.graphAt p h j G := by
  have mono : ∀ {a b : ℕ}, a ≤ b → 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := fun hab => Nat.one_div_le_one_div hab
  have long : ∀ t ∈ Ico (0 : ℝ) 1, ∃ A, I.lineBefore p h j A ∧ ∃ c ∈ Ioo (0 : ℝ) 1, t < c ∧ A = G.part 0 c := by
    intro t ht
    have hcpt : IsCompact (G.run '' Icc 0 t) := isCompact_Icc.image (run_cont G)
    obtain ⟨n₀, hn₀⟩ := hcpt.elim_directed_cover (fun n : ℕ => pt '' {z : ℂ | z.re < I.modulus - 1 / ((n : ℝ) + 1)})
      (fun n => isOpen_left _) (by
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨w, hw, -, hw'⟩ := hr s ⟨hs.1, hs.2.trans_lt ht.2⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hw')
        exact mem_iUnion.2 ⟨n, w, by show w.re < _; linarith, hw.symm⟩)
      (directed_of_isDirected_le fun a b hab => image_mono fun z (hz : z.re < _) => by
        have := mono hab
        show z.re < _; linarith)
    obtain ⟨A, hA, ⟨w, hw, hw'⟩, c, hc, hAc⟩ := hl (max N n₀) (le_max_left _ _)
    refine ⟨A, hA, c, hc, ?_, hAc⟩
    by_contra hct
    have hrun : A.finish = G.run c := by rw [hAc, part_finish]
    obtain ⟨w₁, hw₁, hw₁'⟩ := hn₀ ⟨c, ⟨hc.1.le, not_lt.1 hct⟩, rfl⟩
    have e : w₁ = w := OnePoint.coe_injective (hw₁'.trans (hrun.symm.trans hw))
    have h2 : w₁.re < I.modulus - 1 / ((n₀ : ℝ) + 1) := hw₁
    rw [e, hw'] at h2
    have := mono (le_max_right N n₀)
    linarith
  have run_eq : ∀ {A : Curve} {c t : ℝ}, c ∈ Ioo (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) c → A = G.part 0 c → A.run (t / c) = G.run t := by
    intro A c t hc ht e
    rw [e, N48_3Fin.part_run G ⟨hc.1.le, hc.2.le⟩ ⟨div_nonneg ht.1 hc.1.le, (div_le_one hc.1).2 ht.2⟩, mul_div_cancel₀ _ hc.1.ne']
  have part_eq : ∀ {A : Curve} {c a b : ℝ}, c ∈ Ioo (0 : ℝ) 1 → a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → A = G.part 0 c →
      A.part a b = G.part (c * a) (c * b) := by
    intro A c a b hc ha hb e
    rw [e, N50_2Fin.TailE.part_part G ⟨hc.1.le, hc.2.le⟩ ha hb]
  have off : ∀ t ∈ Ico (0 : ℝ) 1, G.run t ∉ I.oneEdge := by
    rintro t ht ⟨z, hz, hz'⟩
    obtain ⟨w, hw, -, hw'⟩ := hr t ht
    have e : z = w := OnePoint.coe_injective (hz'.trans hw)
    exact hw'.ne (e ▸ hz)
  have hS : G.Simple := by
    have key : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → G.run s ≠ G.run t := by
      intro s t hs hst ht e
      rcases ht.eq_or_lt with rfl | ht'
      · exact off s ⟨hs, hst⟩ (e ▸ h1)
      · obtain ⟨A, hA, c, hc, htc, e'⟩ := long t ⟨hs.trans hst.le, ht'⟩
        rw [← run_eq hc ⟨hs, (hst.trans htc).le⟩ e', ← run_eq hc ⟨hs.trans hst.le, htc.le⟩ e'] at e
        have := hA.1 ⟨div_nonneg hs hc.1.le, (div_le_one hc.1).2 (hst.trans htc).le⟩
          ⟨div_nonneg (hs.trans hst.le) hc.1.le, (div_le_one hc.1).2 htc.le⟩ e
        exact hst.ne ((div_left_inj' hc.1.ne').1 this)
    intro s hs t ht e
    rcases lt_trichotomy s t with h2 | h2 | h2
    · exact absurd e (key s t hs.1 h2 ht.2)
    · exact h2
    · exact absurd e.symm (key t s ht.1 h2 hs.2)
  refine ⟨hS, h0, h1, ?_, ?_, ?_, ?_⟩
  · have : insert (1 : ℝ) {t ∈ unitInterval | G.run t ∈ I.oneEdge} = {1} := by
      refine Subset.antisymm (insert_subset_iff.2 ⟨rfl, fun t ht => ?_⟩) (singleton_subset_iff.2 (mem_insert _ _))
      by_contra hne
      exact off t ⟨ht.1.1, lt_of_le_of_ne ht.1.2 hne⟩ ht.2
    show sInf (insert (1 : ℝ) {t ∈ unitInterval | G.run t ∈ I.oneEdge}) = 1
    rw [this, csInf_singleton]
  · rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with e | e
    · exact Or.inr (by rw [e]; exact h1)
    · obtain ⟨w, hw, h2, h3⟩ := hr t ⟨ht.1, e⟩
      rcases h2.eq_or_lt with e0 | e0
      · exact Or.inl (Or.inr ⟨w, e0.symm, hw.symm⟩)
      · exact Or.inl (Or.inl ⟨w, ⟨e0, h3⟩, hw.symm⟩)
  · intro t ht hst
    obtain ⟨A, hA, c, hc, htc, e⟩ := long t ⟨ht.1.le, ht.2⟩
    obtain ⟨x, z, δ, ζ, ε, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hA.2.2.2.2.1 (t / c)
      ⟨div_pos ht.1 hc.1, (div_lt_one hc.1).2 htc⟩ (by rw [run_eq hc ⟨ht.1.le, htc.le⟩ e]; exact hst)
    have hb0 : 0 < b := h8.trans (h9.trans h10)
    refine ⟨x, z, δ, ζ, ε, c * a, c * b, h1, h2, h3, h4, h5, h6, h7, mul_pos hc.1 h8, ?_, ?_, ?_, ?_⟩
    · rwa [mul_comm, ← lt_div_iff₀ hc.1]
    · rwa [mul_comm, ← div_lt_iff₀ hc.1]
    · nlinarith [hc.1, hc.2]
    · rw [← part_eq hc ⟨h8.le, (h9.trans (h10.trans h11)).le⟩ ⟨hb0.le, h11.le⟩ e]; exact h12
  · intro t ht hst
    obtain ⟨A, hA, c, hc, htc, e⟩ := long t ht
    obtain ⟨x, ε, y', a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hA.2.2.2.2.2 (t / c)
      ⟨div_nonneg ht.1 hc.1.le, (div_lt_one hc.1).2 htc⟩ (by rw [run_eq hc ⟨ht.1, htc.le⟩ e]; exact hst)
    have hb0 : 0 < b := (div_nonneg ht.1 hc.1.le).trans_lt h6
    have ha : a ∈ Icc (0 : ℝ) 1 := by
      rcases h4 with ⟨-, ha, -⟩ | ⟨ha, hat, -⟩
      · rw [ha]; exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨ha.le, (hat.trans (h6.trans h7)).le⟩
    refine ⟨x, ε, y', c * a, c * b, h1, h2, h3, ?_, h5, ?_, ?_, ?_⟩
    · rcases h4 with ⟨ht0, ha, hy'⟩ | ⟨ha, hat, hy'⟩
      · exact Or.inl ⟨(div_eq_zero_iff.1 ht0).resolve_right hc.1.ne', by rw [ha, mul_zero], hy'⟩
      · exact Or.inr ⟨mul_pos hc.1 ha, by rwa [mul_comm, ← lt_div_iff₀ hc.1], hy'⟩
    · rwa [mul_comm, ← div_lt_iff₀ hc.1]
    · nlinarith [hc.1, hc.2]
    · rw [← part_eq hc ha ⟨hb0.le, h7.le⟩ e]; exact h8

end IGBlueprint.Lib.N79_1RulMov
