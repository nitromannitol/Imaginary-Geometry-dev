import IGBlueprint.Lib.N50_2FinYGen
import IGBlueprint.Lib.N50_2FinYUnq
import IGBlueprint.Lib.N50_2FinZMks

/-!
# Node 50.2, step `LowStep`: the lower fields at the place of the target

`LowOne` is the corrected `LowStep`: the two rays from the place are read with one common index shift `m` (the marks and the walls do not see it).
`lowOne : LowOne`. For a place which is a mark of the typical list, `m` is read at the mark. For a new place, `aft_ae` gives a shift for each lower disk, and
`hub_common` shows that it is the same for all of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N50_2Fin.LastZ IGBlueprint.Lib.N50_2Fin.LowY
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Fit Two flw)

/-- **The fields of the lower disks at the place of the target**, with one index shift of the two rays. -/
def LowOne : Prop := Inp → ∀ K, narrow K → ∀ u ∈ H, ∀ Ψ : HField → Prop, (∀ᵐ g ∂(criticalPair K).field K, Ψ g) →
  ∀ z L R, Rays K z L R → Cln K z L R fun d => ∀ A B q L' R' a b, Mk (pnt d (plc d u) A B) q L' R' a b → Wo (dual K) (wls A B) →
    ∃ m : ℤ, let e := pnt d (plc d u) (A.addIndex m) (B.addIndex m)
      ∀ l : Lens, l.atWalls e.k (e.b.walls e.j) .left → l.scaled →
        Ψ (l.lowerField e.k e.u (e.b.actual e.k e.j)) ∧ l.lowerBlock e.u e.c = pairedFill e.K (l.lowerField e.k e.u (e.b.actual e.k e.j))

namespace LowY

variable {K : ℝ} {Ψ : HField → Prop}

theorem gi_add (A : Ray) (m : ℤ) : (A.addIndex m).groundIndex = A.groundIndex - m := by
  have h : Ray.atClock ⊤ (A.addIndex m) 0 = (Ray.atClock ⊤ A 0).addIndex m := rfl
  unfold Ray.groundIndex
  rw [h, N26_1Fin.index_addIndex]; ring

theorem wls_add (A B : Ray) (m : ℤ) : wls (A.addIndex m) (B.addIndex m) = wls A B := by
  have e0 : ∀ (C : Ray) (i j : ℤ), (C.addIndex i).addIndex j = C.addIndex (i + j) := fun C i j => funext fun n => PlaneTurn.addIndex_addIndex _ i j
  have e2 : m + (A.groundIndex - m) = A.groundIndex := by ring
  unfold wls Ray.ground Ray.companion
  rw [gi_add, e0, e0, e2]

/-- **The typical marks**: the fields and the blocks of the lower disks. -/
theorem mark_ae (I : Inp) (hK : narrow K) {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} (T : ∀ i, Two (dual K) (q i) (L i) (R i))
    (hΨ : ∀ᵐ g ∂(criticalPair K).field K, Ψ g) : ∀ᵐ h ∂plaw (sd (dual K)), ∀ j (l : Lens), l.atWalls (dual K) (wls (L j h) (R j h)) .left → l.scaled →
      Lows K Ψ l (q j) (ctr (dual K) h) h (L j h).groundIndex := by
  have hk := flw hK.1
  have hF := N48_3Fin.fill_dev hK.1 I.h362
  filter_upwards [ae_all_iff.2 fun j => low_ae I hK (T j) hΨ, ae_all_iff.2 fun j => N48_1Fin.past_ae I.h344 hK hF.cont (T j)] with h h1 h2 j l hl hs
  obtain ⟨N, -, -, -, -, H'⟩ := (h2 j).lens hK
  have h3 := h1 j l hl hs
  have h4 := (H' l hl hs).2.2
  rw [sec_eq hk] at h3 h4
  exact ⟨h3, h4⟩

end LowY

/-- **The lower fields at the place of the target.** -/
theorem lowOne : LowOne := by
  intro I K hK u hu Ψ hΨ z L R hR
  have hk := flw hK.1
  have h2K := N48_1Fin.dual_wide hK
  have hF := N48_3Fin.fill_dev hK.1 I.h362
  have hΨ' : ∀ᵐ g ∂(criticalPair K).field K, Ψ g ∧ Pn K g := hΨ.and (pn_ae hF (by linarith [hK.1]))
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hzw : z i = z j
  · refine ae_of_all _ fun h hc => absurd hc.1 ?_
    show ¬ (hst K z L R h i j).c.through (z i) < (hst K z L R h i j).c.through (z j)
    rw [hzw]; exact lt_irrefl _
  obtain ⟨q, L', R', a, b, S, T, qa, -, -, -, -, -, hP⟩ := place_ae I hK hu hR hzw
  filter_upwards [hP, mark_ae I hK T hΨ', aft_ae I hK S T hΨ' (z i) hu] with h h1 h2 h3 hc A B q₂ L₂ R₂ a₂ b₂ M₂ _
  obtain ⟨e, e', M, G, A₀, B₀, P⟩ := h1 hc
  set d := hst K z L R h i j with hd
  set p := plc d u with hp
  have qb₂ : q₂ b₂ = p := M₂.u
  have w₂ : wls (L₂ b₂) (R₂ b₂) = wls A B := M₂.wu
  -- it is enough to have one index
  suffices ∃ m : ℤ, ∀ l : Lens, l.atWalls (dual K) (wls A B) .left → l.scaled → Lows K Ψ l p (ctr (dual K) h) h m by
    obtain ⟨m, hm⟩ := this
    refine ⟨A.groundIndex - m, fun l hl hs => ?_⟩
    have hl' : l.atWalls (dual K) (wls A B) .left := by rw [← wls_add A B (A.groundIndex - m)]; exact hl
    obtain ⟨r1, r2⟩ := hm l hl' hs
    have ef : (pnt d p (A.addIndex (A.groundIndex - m)) (B.addIndex (A.groundIndex - m))).b.actual (dual K) 1 = shift h (m * period (dual K)) := by
      show shift h ((A.addIndex (A.groundIndex - m)).groundIndex * (sd (dual K)).r) = _
      rw [gi_add, per_eq hk, sub_sub_cancel]
    show Ψ (l.lowerField (dual K) p ((pnt d p _ _).b.actual (dual K) 1)) ∧ l.lowerBlock p (ctr (dual K) h) =
      pairedFill K (l.lowerField (dual K) p ((pnt d p _ _).b.actual (dual K) 1))
    rw [ef]; exact ⟨r1, r2⟩
  rcases P with ⟨m, qm, -, -⟩ | ⟨x, y, D, 𝒱, H₀, -, -⟩
  · -- the place is a mark
    have e1 : wls (L₂ b₂) (R₂ b₂) = wls (L' m h) (R' m h) := wls_uniq h2K M₂.geo G.geo M₂.sites.dy S.dy (i := b₂) (j := m) (qb₂.trans qm.symm)
    refine ⟨(L' m h).groundIndex, fun l hl hs => ?_⟩
    rw [← w₂, e1] at hl
    obtain ⟨⟨r1, -⟩, r2⟩ := h2 m l hl hs
    rw [← qm]; exact ⟨r1, r2⟩
  · -- a new place
    obtain ⟨S', G'⟩ := H₀.gen G h2K S.dense
    have e1 : wls (L₂ b₂) (R₂ b₂) = wl x y D := by
      refine (wls_uniq h2K M₂.geo G' M₂.sites.dy S'.dy (i := b₂) (j := 0) qb₂).trans ?_
      show wls x.sequence (y.addIndex (-D)).sequence = _
      have := N34_5Fin.wls_eq (E' := y) H₀.nx.1 0 (-D)
      rwa [N26_1Fin.addIndex_zero, sub_zero] at this
    obtain ⟨c1, c2, -⟩ := N48_1Fin.diskAt_spec (M.right h2K) (M.mem_right hc)
    have wa : wls (L' a h) (R' a h) = d.b.walls d.i := M.wz
    have hC : Len (ctr (dual K) h) (z i) (dual K) (wls (L' a h) (R' a h)) .right d.C := by
      rw [← qa]; exact geo_len G.geo h2K S.dy (i := a) (by rw [wa]; exact c1)
    have hpC : d.C.project u + z i = p := by
      have t1 := (plc_mem hc hu).1
      have t2 : d.inC (pt u) = pt (d.C.project u + z i) := N34_5FinPrj.chartAt_pt c1.1.1 (z i) hu
      exact OnePoint.coe_injective (t2.symm.trans t1)
    have hSz : Sm (ctr (dual K) h) ((ctr (dual K) h).through (z i)) (z i) := by rw [← qa]; exact G.sm h2K S.dy a
    have each : ∀ l : Lens, l.atWalls (dual K) (wls A B) .left → l.scaled → ∃ m : ℤ, Lows K (fun g => Ψ g ∧ Pn K g) l p (ctr (dual K) h) h m :=
      fun l hl hs => by
        rw [← w₂, e1] at hl
        exact h3 d.C l _ _ p hC hSz c2 hpC (hub_len H₀ hl) H₀.M hs
    by_cases hne : ∃ l : Lens, l.atWalls (dual K) (wls A B) .left ∧ l.scaled
    · obtain ⟨l₀, f1, f2⟩ := hne
      obtain ⟨m, hm⟩ := each l₀ f1 f2
      refine ⟨m, fun l hl hs => ?_⟩
      obtain ⟨m', hm'⟩ := each l hl hs
      rw [← w₂, e1] at hl f1
      have := hub_common hk h2K H₀ G (g := fun j => (L' j h).groundIndex) (fun j l hl hs => (h2 j l hl hs).1.2) hl f1 hm'.1.2 hm.1.2
      rw [this] at hm'
      exact ⟨hm'.1.1, hm'.2⟩
    · exact ⟨0, fun l hl hs => absurd ⟨l, hl, hs⟩ hne⟩

end IGBlueprint.Lib.N50_2Fin
