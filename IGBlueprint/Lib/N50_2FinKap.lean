import IGBlueprint.Lib.N50_2FinLev
import IGBlueprint.Lib.N8_2FinRst
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N50_2FinRes

/-!
# Node 50.2: the chord of the lower disk and the path to the target, on one clock

`exists_kap`: after the last time at the label, the chord `b` of the lower disk is the projection `β` of the filling of the upper disk, on the clock
`κ`, up to the two charts. `fut_run`: the chord after its restart is the function `f` in the chart `toV`, on the clock `ψ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open IGBlueprint.Lib.N36_2Fin (Sv Past Prj Lnk fw vis usr)

local notation "I" => unitInterval

variable {d : Host} {Q Q' : ℝ → ℝ} {r₁ m₁ : ℝ} {m : ℝ → ℝ} {β : Curve}

/-- **The chord of the lower disk is the projection of the filling of the upper disk**, on the clock `κ`. -/
structure Kap (d : Host) (β : Curve) (q₀ m' : ℝ) (κ : ℝ → ℝ) : Prop where
  clk : Mon κ q₀ 1 0 m'
  lt : m' < 1
  run : ∀ p ∈ Icc q₀ 1, d.inC (β.run (κ p)) = d.inV ((graphPath d.K (criticalPair d.K) d.v).run p)

theorem exists_kap (hr : 0 ≤ r₁) (cC : ContinuousOn d.inC (closure half)) (cV : ContinuousOn d.inV (closure half)) (hq : d.q ∈ H) (P : Prj (pairedFill d.K d.v) (graphPath d.K (criticalPair d.K) d.v) pole 1 Q)
    (P' : Prj (upF d) β (pt d.q) ((upF d).firstTime {pt d.q}) Q') (L : Lev d Q Q' r₁ m₁ m) (hβ : ∀ t ∈ I, β.run t ∈ closure half)
    (hb : ∀ t ∈ I, (graphPath d.K (criticalPair d.K) d.v).run t ∈ closure half) :
    ∃ m' κ, Kap d β (Q r₁) m' κ := by
  set τ := (upF d).firstTime {pt d.q} with hτ
  set b := graphPath d.K (criticalPair d.K) d.v with hbd
  have hr1 := L.lt.le
  have hsub : Icc r₁ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hr
  have hm : ∀ x ∈ Icc r₁ 1, m x ∈ Icc 0 τ := fun x hx => ⟨(L.clk.maps x hx).1, (L.bef x hx).le⟩
  have hQ1 : Q 1 = 1 := by
    obtain ⟨x, hx, e⟩ : (1 : ℝ) ∈ Q '' Icc 0 1 := by rw [P.img]; exact ⟨zero_le_one, le_rfl⟩
    exact le_antisymm (P.mapsQ ⟨zero_le_one, le_rfl⟩).2 (e.symm.le.trans (P.mono hx ⟨zero_le_one, le_rfl⟩ hx.2))
  have hQ0 : Q' 0 = 0 := by
    have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, P'.pos.le⟩
    obtain ⟨x, hx, e⟩ : (0 : ℝ) ∈ Q' '' Icc 0 τ := by rw [P'.img]; exact ⟨le_rfl, zero_le_one⟩
    exact le_antisymm (e ▸ P'.mono h0 hx hx.1) (P'.mapsQ h0).1
  have M1 : Mon Q r₁ 1 (Q r₁) 1 := by
    have := Mon.of_cont (P.mono.mono hsub) (P.contQ.mono hsub) hr1
    rwa [hQ1] at this
  have M2 : Mon (Q' ∘ m) r₁ 1 0 (Q' m₁) := by
    have h1 := Mon.of_cont (f := Q' ∘ m) (a := r₁) (b := 1) (fun x hx y hy hxy => P'.mono (hm x hx) (hm y hy) (L.clk.mono hx hy hxy))
      (P'.contQ.comp L.clk.cont hm) hr1
    have e1 : (Q' ∘ m) r₁ = 0 := by show Q' (m r₁) = 0; rw [L.clk.left hr1, hQ0]
    have e2 : (Q' ∘ m) 1 = Q' m₁ := by show Q' (m 1) = _; rw [L.clk.right hr1]
    rwa [e1, e2] at h1
  obtain ⟨κ, K1, -, K3⟩ := M1.quot M2 L.lvl
  have h1r : (1 : ℝ) ∈ Icc r₁ 1 := ⟨hr1, le_rfl⟩
  have hm1 : m 1 = m₁ := L.clk.right hr1
  have hmI := hm 1 h1r
  rw [hm1] at hmI
  have hmlt : m₁ < τ := by rw [← hm1]; exact L.bef 1 h1r
  refine ⟨Q' m₁, κ, K1, lt_of_le_of_ne (P'.mapsQ hmI).2 fun e => ?_, ?_⟩
  · -- the level of the label is not reached
    have hτI : τ ∈ Icc 0 τ := ⟨P'.pos.le, le_rfl⟩
    have h1 : Q' τ = 1 := le_antisymm (P'.mapsQ hτI).2 (e ▸ P'.mono hmI hτI hmlt.le)
    have h2 := (P'.inj _ hmI _ hτI).1 (e.trans h1.symm)
    have h3 : pt d.q ∈ Past (upF d) τ := ⟨τ, ⟨P'.pos.le, le_rfl⟩, P'.at_⟩
    rw [N36_2Fin.sv_empty h3] at h2
    obtain ⟨v, h4, -⟩ := (N36_2Fin.exists_cell (N36_2Fin.isClosed_past _ _) (subset_closure (⟨_, hq, rfl⟩ : pt d.q ∈ half)) (P'.not_mem hmlt)).comp
    rw [h2] at h4
    exact h4
  · -- the identity off the end, and at the end
    have hκI : ∀ p ∈ Icc (Q r₁) 1, κ p ∈ I := fun p hp => ⟨(K1.maps p hp).1, (K1.maps p hp).2.trans (P'.mapsQ hmI).2⟩
    have hpI : ∀ p ∈ Icc (Q r₁) 1, p ∈ I := fun p hp => ⟨(P.mapsQ (hsub ⟨le_rfl, hr1⟩)).1.trans hp.1, hp.2⟩
    have c1 : ContinuousOn (fun p => d.inC (β.run (κ p))) (Icc (Q r₁) 1) :=
      cC.comp ((N1_2.continuousOn_run β).comp K1.cont hκI) fun p hp => hβ _ (hκI p hp)
    have c2 : ContinuousOn (fun p => d.inV (b.run p)) (Icc (Q r₁) 1) :=
      cV.comp ((N1_2.continuousOn_run b).mono hpI) fun p hp => hb _ (hpI p hp)
    have key : EqOn (fun p => d.inC (β.run (κ p))) (fun p => d.inV (b.run p)) (Ico (Q r₁) 1) := by
      intro p hp
      set A : Set ℝ := Icc r₁ 1 ∩ Q ⁻¹' {p} with hA
      have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
        ((P.contQ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
      have hAn : A.Nonempty := by
        obtain ⟨x, hx, e⟩ := M1.surj p ⟨hp.1, hp.2.le⟩
        exact ⟨x, hx, e⟩
      obtain ⟨x, ⟨hx, ex⟩, hmax⟩ := hAc.exists_isGreatest hAn
      have ex : Q x = p := ex
      have hx1 : x < 1 := lt_of_le_of_ne hx.2 fun e => by rw [e, hQ1] at ex; exact absurd ex.symm (ne_of_lt hp.2)
      have hQlt : ∀ u ∈ Icc (0 : ℝ) 1, x < u → Q x < Q u := fun u hu hxu => by
        have hu' : u ∈ Icc r₁ 1 := ⟨hx.1.trans hxu.le, hu.2⟩
        refine lt_of_le_of_ne (P.mono (hsub hx) hu hxu.le) fun e => ?_
        exact absurd (hmax ⟨hu', show Q u = p from e ▸ ex⟩) (not_le.2 hxu)
      have e1 : (pairedFill d.K d.v).run x = b.run (Q x) := P.run x (hsub hx) fun s hs u hu hsx hxu e =>
        absurd (P.mono hs (hsub hx) hsx.le) (not_le.2 (e ▸ hQlt u hu hxu))
      have e2 : (upF d).run (m x) = β.run (Q' (m x)) := by
        refine P'.run _ (hm x hx) fun s hs u hu hsx hxu e => ?_
        have h1 : Q' (m x) < Q' u := by
          refine lt_of_le_of_ne (P'.mono (hm x hx) hu hxu.le) fun e' => ?_
          rcases le_or_gt u m₁ with h2 | h2
          · obtain ⟨y, hy, rfl⟩ := L.clk.surj u ⟨hu.1, h2⟩
            have hxy : x < y := lt_of_not_ge fun h => absurd (L.clk.mono hy hx h) (not_le.2 hxu)
            exact absurd ((L.lvl x hx y hy).2 e') (hQlt y (hsub hy) hxy).ne
          · have h3 : Q' (m x) = Q' (m 1) := le_antisymm (P'.mono (hm x hx) (hm 1 h1r) (L.clk.mono hx h1r hx.2))
              (e' ▸ P'.mono (hm 1 h1r) hu (hm1 ▸ h2.le))
            exact absurd ((L.lvl x hx 1 h1r).2 h3) (hQlt 1 (hsub h1r) hx1).ne
        exact absurd (P'.mono hs (hm x hx) hsx.le) (not_le.2 (e ▸ h1))
      have e3 := L.run x hx
      show d.inC (β.run (κ p)) = d.inV (b.run p)
      rw [e2, e1] at e3
      rw [← ex, K3 x hx]; exact e3
    rcases (P.mapsQ (hsub ⟨le_rfl, hr1⟩)).2.eq_or_lt with h | h
    · exfalso
      have h2 := (P.inj _ (hsub ⟨le_rfl, hr1⟩) 1 ⟨zero_le_one, le_rfl⟩).1 (h.trans hQ1.symm)
      rw [N36_2Fin.sv_empty (show pole ∈ Past (pairedFill d.K d.v) 1 from ⟨1, ⟨zero_le_one, le_rfl⟩, P.at_⟩)] at h2
      obtain ⟨v, h4, -⟩ := (N36_2Fin.exists_cell (N36_2Fin.isClosed_past _ _) N1_1.pole_mem_closure_half (P.not_mem L.lt)).comp
      rw [h2] at h4
      exact h4
    · exact key.of_subset_closure c1 c2 Ico_subset_Icc_self (by rw [closure_Ico h.ne])

/-- **The future of a full stage as a function.** -/
theorem fut_run {a : Stage} (ha : a ∈ GoodSt) {T : ℝ≥0} (hT : 0 < T) : ∃ (f : ℝ → Sph) (ψ : ℝ → ℝ), ContinuousOn f I ∧
    a.liftedFuture T = Curve.ofFun f ∧ f 0 = pt 0 ∧ f 1 = pole ∧ (∀ u ∈ I, u < 1 → f u ≠ pole) ∧ (∀ u ∈ I, f u ∈ closure half) ∧
    Mon ψ 0 1 (usr T) 1 ∧ ∀ u ∈ I, a.fromTime (ψ u) = a.zipChart T (f u) := by
  obtain ⟨e, he, heW, key⟩ := N8_2Fin.exists_rest ha hT
  obtain ⟨hZc, hZm, hZi⟩ := N8_2Fin.zip_facts ha hT
  have hl : a.life = ⊤ := ha.2.1
  have hle : e.life = ⊤ := he.2.1
  have hE : a.liftedFuture T = e.path := by
    refine N4_6Lifted.liftedFuture_eq ha.1 he.1 ha.2.2.1.1 he.2.2.1.1 ha.2.2.2 he.2.2.2 hT (by rw [hl]; exact ENNReal.coe_lt_top)
      (by rw [hl, hle]; exact ENNReal.top_sub_coe.symm) fun s _ => ?_
    rw [heW]; rfl
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  have hG := N4_3Start.fromTime_continuousOn he.1
  have hlow : ∀ {c : Stage} {u : ℝ}, u < 1 → c.fromTime u = pt (c.η (u / (1 - u)).toNNReal) := fun h => ite_eq_left h
  have hone : ∀ {c : Stage}, c.life = ⊤ → c.fromTime 1 = pole := fun h => by
    unfold Stage.fromTime; rw [ite_eq_right (lt_irrefl _)]; exact ite_eq_left h
  have hdn : ∀ u ∈ I, 0 < 1 + (T : ℝ) * (1 - u) := fun u hu => by have := mul_nonneg hT'.le (sub_nonneg.2 hu.2); linarith
  set ψ : ℝ → ℝ := fun u => 1 - (1 - u) / (1 + T * (1 - u)) with hψ
  have h0 : ψ 0 = usr T := by simp only [hψ, usr]; have := hdn 0 ⟨le_rfl, zero_le_one⟩; field_simp; try ring
  have h1 : ψ 1 = 1 := by simp [hψ]
  have hm : MonotoneOn ψ (Icc 0 1) := fun x hx y hy hxy => by
    have h2 := hdn x hx
    have h3 := hdn y hy
    refine sub_le_sub_left ?_ _
    rw [div_le_div_iff₀ h3 h2]; nlinarith
  have hc : ContinuousOn ψ (Icc 0 1) := by
    refine continuousOn_const.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => (hdn u hu).ne')
  have M := Mon.of_cont hm hc zero_le_one
  rw [h0, h1] at M
  refine ⟨e.fromTime, ψ, hG, hE, ?_, hone hle, fun u hu h => ?_, fun u hu => ?_, M, fun u hu => ?_⟩
  · rw [hlow one_pos, show ((0 : ℝ) / (1 - 0)).toNNReal = 0 by simp, he.1.1.1]
  · rw [hlow h]; exact OnePoint.coe_ne_infty _
  · refine (N8_2Fin.cont_path he.1).1 ?_
    rw [show e.path = Curve.ofRaw (N1_1.rawOf hG) from N1_1.ofFun_eq_rawOf hG, N19_2.trace_ofRaw]
    exact ⟨⟨u, hu⟩, rfl⟩
  · rcases hu.2.eq_or_lt with rfl | h
    · rw [h1, hone hl, hone hle, hZi]
    · have h2 := hdn u hu
      have h3 : 0 < 1 - u := by linarith
      have h4 : ψ u < 1 := by have := div_pos h3 h2; show 1 - _ < 1; linarith
      rw [hlow h4, hlow h, ← key]
      congr 2
      have h5 : ψ u / (1 - ψ u) = T + u / (1 - u) := by
        have : 1 - ψ u = (1 - u) / (1 + T * (1 - u)) := by simp only [hψ]; ring
        rw [this]; simp only [hψ]; field_simp; ring
      rw [h5, Real.toNNReal_add hT'.le (div_nonneg hu.1 h3.le), Real.toNNReal_coe]

end IGBlueprint.Lib.N50_2Fin
