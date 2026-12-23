import IGBlueprint.Lib.N36_2FinScl
import IGBlueprint.Lib.N36_2FinTarAbs
import IGBlueprint.Lib.N36_2FinPhyMap
import IGBlueprint.Lib.N49_2FinOrd
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 50.2, step `LastStep`: the projection of a dilated curve

`prj_dil`: if `b` is the projection of `A` to the pole and `b'` the projection of the dilated curve, then `b'` is the dilated `b`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Sv Past Prj)

local notation "I" => unitInterval

variable {A b b' : Curve} {Q Q' : ℝ → ℝ} {s : ℝ}

theorem past_dil {e : I ≃o I} (he : ∀ t : I, (A.map (dilation s)).run (e t) = dilation s (A.run t)) (t : I) :
    Past (A.map (dilation s)) (e t) = dilation s '' Past A t := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hrI : r ∈ I := ⟨hr.1, hr.2.trans (e t).2.2⟩
    have h1 := he (e.symm ⟨r, hrI⟩)
    rw [OrderIso.apply_symm_apply] at h1
    refine ⟨_, ⟨_, ⟨(e.symm ⟨r, hrI⟩).2.1, ?_⟩, rfl⟩, h1.symm⟩
    have h2 : e.symm ⟨r, hrI⟩ ≤ t := (e.symm_apply_le).2 (Subtype.coe_le_coe.1 hr.2)
    exact Subtype.coe_le_coe.2 h2
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have hrI : r ∈ I := ⟨hr.1, hr.2.trans t.2.2⟩
    exact ⟨e ⟨r, hrI⟩, ⟨(e _).2.1, Subtype.coe_le_coe.2 (e.monotone (Subtype.coe_le_coe.1 hr.2))⟩, he ⟨r, hrI⟩⟩

theorem sv_dil (hs : 0 < s) {P : Set Sph} (hP : P ⊆ closure half) : Sv (dilation s '' P) pole = dilation s '' Sv P pole := by
  have h := N36_2Fin.Phy.active_map (f := dilation s) (N36_2Fin.Scl.cont_dil hs).continuousOn (N36_2Fin.Scl.inj_dil hs).injOn hP N1_1.pole_mem_closure_half
  rw [PocketExist.image_dil_half hs] at h
  exact h

theorem last_lvl (P : Prj A b pole 1 Q) {q : ℝ} (hq : q ∈ I) : ∃ x ∈ I, Q x = q ∧ ∀ u ∈ I, x < u → Q x < Q u := by
  have hAc : IsCompact (I ∩ Q ⁻¹' {q}) := isCompact_Icc.of_isClosed_subset (P.contQ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hAn : (I ∩ Q ⁻¹' {q}).Nonempty := by
    have : q ∈ Q '' Icc 0 1 := by rw [P.img]; exact hq
    obtain ⟨x, hx, e⟩ := this; exact ⟨x, hx, e⟩
  obtain ⟨x, ⟨hx, ex⟩, hmax⟩ := hAc.exists_isGreatest hAn
  have ex : Q x = q := ex
  refine ⟨x, hx, ex, fun u hu hxu => lt_of_le_of_ne (P.mono hx hu hxu.le) fun e => ?_⟩
  exact absurd (hmax ⟨hu, show Q u = q from e ▸ ex⟩) (not_le.2 hxu)

theorem run_lvl (P : Prj A b pole 1 Q) {x : ℝ} (hx : x ∈ I) (h : ∀ u ∈ I, x < u → Q x < Q u) : A.run x = b.run (Q x) :=
  P.run x hx fun _ hs u hu hsx hxu e => absurd (P.mono hs hx hsx.le) (not_le.2 (e ▸ h u hu hxu))

/-- **The projection of the dilated curve is the dilated projection.** -/
theorem prj_dil (hs : 0 < s) (hA : A.trace ⊆ closure half) (h0 : A.run 0 ≠ A.run 1) (P : Prj A b pole 1 Q)
    (P' : Prj (A.map (dilation s)) b' pole 1 Q') : b' = b.map (dilation s) := by
  have hc := N36_2Fin.Scl.cont_dil hs
  have nc : N36_2Fin.NC A.run := N49_2Fin.nc_of_ne (a := 0) (b := 1) h0
  obtain ⟨e, he⟩ : ∃ e : I ≃o I, ∀ t : I, (A.map (dilation s)).run (e t) = dilation s (A.run t) := by
    refine N36_2Fin.run_iso (F := dilation s ∘ A.run) (hc.comp (N17_2Window.continuous_run A)).continuousOn fun a ha b hb hab => ?_
    obtain ⟨t, ht, h1⟩ := nc a ha b hb hab
    exact ⟨t, ht, fun h2 => h1 (N36_2Fin.Scl.inj_dil hs h2)⟩
  have hsub : ∀ t : I, Past A t ⊆ closure half := fun t => by
    rintro _ ⟨r, hr, rfl⟩; exact hA ⟨r, ⟨hr.1, hr.2.trans t.2.2⟩, rfl⟩
  have lvl : ∀ t u : I, Q t = Q u ↔ Q' (e t) = Q' (e u) := fun t u => by
    rw [P.inj t t.2 u u.2, P'.inj (e t) (e t).2 (e u) (e u).2, past_dil he, past_dil he, sv_dil hs (hsub t), sv_dil hs (hsub u)]
    exact (image_injective.2 (N36_2Fin.Scl.inj_dil hs)).eq_iff.symm
  have ex : ∀ q : I, ∃ t : I, Q t = q := fun q => by
    have : (q : ℝ) ∈ Q '' Icc 0 1 := by rw [P.img]; exact q.2
    obtain ⟨x, hx, h⟩ := this; exact ⟨⟨x, hx⟩, h⟩
  choose T hT using ex
  have key : ∀ (q : ℝ) (hq : q ∈ I) (t : I), Q t = q → Q' (e (T ⟨q, hq⟩)) = Q' (e t) := fun q hq t h => (lvl _ _).1 ((hT _).trans h.symm)
  set κ : ℝ → ℝ := fun q => if h : q ∈ I then Q' (e (T ⟨q, h⟩)) else 0 with hκ
  have hκt : ∀ t : I, κ (Q t) = Q' (e t) := fun t => by
    have hq := P.mapsQ t.2
    show dite _ _ _ = _
    rw [dite_eq_left hq]; exact key _ hq t rfl
  have M : N62_7Fin.Clk κ := by
    refine ⟨fun q hq q' hq' h => ?_, fun q hq => ?_, fun r hr => ?_⟩
    · obtain ⟨t, rfl⟩ : ∃ t : I, Q t = q := ⟨_, hT ⟨q, hq⟩⟩
      obtain ⟨u, rfl⟩ : ∃ t : I, Q t = q' := ⟨_, hT ⟨q', hq'⟩⟩
      rw [hκt, hκt]
      rcases le_total t u with h1 | h1
      · exact P'.mono (e t).2 (e u).2 (Subtype.coe_le_coe.2 (e.monotone h1))
      · exact ((lvl t u).1 (le_antisymm h (P.mono u.2 t.2 (Subtype.coe_le_coe.2 h1)))).le
    · obtain ⟨t, rfl⟩ : ∃ t : I, Q t = q := ⟨_, hT ⟨q, hq⟩⟩
      rw [hκt]; exact P'.mapsQ (e t).2
    · have : r ∈ Q' '' Icc 0 1 := by rw [P'.img]; exact hr
      obtain ⟨x, hx, rfl⟩ := this
      refine ⟨Q (e.symm ⟨x, hx⟩), P.mapsQ (e.symm ⟨x, hx⟩).2, ?_⟩
      rw [hκt, OrderIso.apply_symm_apply]
  have h2 : Curve.ofFun (dilation s ∘ b.run) = Curve.ofFun b'.run := by
    refine N62_7Fin.ofFun_reparam (N17_2Window.continuous_run b').continuousOn M fun q hq => ?_
    rcases hq.2.eq_or_lt with rfl | h1
    · have := M.one
      rw [this]
      show b'.run 1 = dilation s (b.run 1)
      rw [P.fin, P'.fin]; rfl
    · obtain ⟨x, hx, rfl, hl⟩ := last_lvl P hq
      rw [hκt ⟨x, hx⟩, ← run_lvl P' (e ⟨x, hx⟩).2 fun u hu hxu => ?_, he ⟨x, hx⟩]
      · show dilation s (A.run x) = dilation s (b.run (Q x))
        rw [run_lvl P hx hl]
      · have h3 : (⟨x, hx⟩ : I) < e.symm ⟨u, hu⟩ := (e.lt_symm_apply).2 (Subtype.coe_lt_coe.1 hxu)
        have h4 := hl _ (e.symm ⟨u, hu⟩).2 (Subtype.coe_lt_coe.2 h3)
        refine lt_of_le_of_ne (P'.mono (e ⟨x, hx⟩).2 hu hxu.le) fun h5 => h4.ne ?_
        have h6 := (lvl ⟨x, hx⟩ (e.symm ⟨u, hu⟩)).2
        rw [OrderIso.apply_symm_apply] at h6
        exact h6 h5
  rw [N62_7Fin.ofFun_run] at h2
  exact h2.symm

end IGBlueprint.Lib.N50_2Fin.LastZ
