import IGBlueprint.Lib.N50_2FinUlr

/-!
# Node 50.2, `KerStep`: the step `LenStep`

`lenStep`: given the walls of the two labels, the field of the lower disk and the fields of all other lenses of the second label, the field of a lens in the
upper disk is critical. The labels and the points `p r` are marks of one list (`exists_env`); the rays of the list at the two labels are almost surely the
given ones.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls len sec act Geo Sites)
open IGBlueprint.Lib.N36_2Fin (flw inR lawR inR_null)
open IGBlueprint.Lib.N48_2Fin (Env lE rec_ac)
open IGBlueprint.Lib.N48_3Fin (Zd zd_meas zd_q)
open IGBlueprint.Lib.N57_2Fin (Jc)

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- **The law of the field of a lens** given the record, for the rays of a list. -/
theorem env_len (E : Env K G F q L R) (i m a : ℕ) (c : ℕ → ℕ) : Given (PL K q L R i m a)
    (fun h => (((N34_5Fin.wal L R i h, N34_5Fin.wal L R m h), Lo K q L R m a i h), fun r => Lo K q L R m a (c r) h)) (Lw K q L R m a) fun _ => Jc K := by
  obtain ⟨Y, _, Q, M, hQ, hK, hharm⟩ := E.kern i m
  have hac := pl_ac (K := K) (q := q) (L := L) (R := R) i m a
  have hD := dl_rec E a hQ
  have hq := zd_q E (i := i) hD
  exact len_law E hQ hK hharm (N30_4Fin.Recovers.pair (N30_4Fin.Recovers.pair
    (rec_ac (N30_4Fin.Recovers.trans hq (N30_4Fin.Recovers.pair (E.wal_i hQ) (E.wal_m hQ))) hac) (oth_low E a i hQ))
    (N30_4FinJoi.recovers_pi ((zd_meas E (i := i) hD).mono_ac hac) fun r => oth_low E a (c r) hQ))

/-- **Step `LenStep`.** -/
theorem lenStep : LenStep := by
  intro I K z L R hK hR i j hij p n
  have hk := flw hK.1
  obtain ⟨q, hS, hr⟩ := N34_5Fin.exists_sites (fun r => Nat.casesOn r (z i) p) (z j)
  obtain ⟨a, ha⟩ := hr 0
  choose c hc using fun r => hr (r + 1)
  obtain ⟨m, hm⟩ := hS.mem
  have ha : q a = z i := ha
  have hc : ∀ r, q (c r) = p r := hc
  obtain ⟨F, L', R', E⟩ := N48_2Fin.exists_env hK I.h344 (N48_3Fin.fill_dev hK.1 I.h362) hS.dense hS.dy
  -- the rays at the two labels are the given ones
  have e1 : ∀ᵐ h ∂plaw (sd (dual K)), L i h = L' a h := N36_2Fin.smp_eq hk (hR.two i).1 (ha ▸ ((E.base a).left a).2)
  have e2 : ∀ᵐ h ∂plaw (sd (dual K)), R i h = R' a h := N36_2Fin.smp_eq hk (hR.two i).2 (ha ▸ ((E.base a).right a).2)
  have e3 : ∀ᵐ h ∂plaw (sd (dual K)), L j h = L' m h := N36_2Fin.smp_eq hk (hR.two j).1 (hm ▸ ((E.base m).left m).2)
  have e4 : ∀ᵐ h ∂plaw (sd (dual K)), R j h = R' m h := N36_2Fin.smp_eq hk (hR.two j).2 (hm ▸ ((E.base m).right m).2)
  have hw : ∀ᵐ h ∂plaw (sd (dual K)), wal2 L R i j h = (N34_5Fin.wal L' R' a h, N34_5Fin.wal L' R' m h) := by
    filter_upwards [e1, e2, e3, e4] with h a1 a2 a3 a4
    unfold wal2
    rw [a1, a2, a3, a4]; rfl
  have hlow : ∀ᵐ h ∂plaw (sd (dual K)), ∀ l : Lens, low (hst K z L R h i j) l = l.lowerField (dual K) (q m) (sec (dual K) L' m h) := by
    filter_upwards [e3] with h a3 l
    show l.lowerField (dual K) (z j) (wallSection (dual K) (L j) id h) = l.lowerField (dual K) (q m) (wallSection (dual K) (L' m) id h)
    unfold wallSection
    rw [hm, a3]
  -- the event
  have hEv : ∀ᵐ h ∂plaw (sd (dual K)), h ∈ EL K q L' R' a m (c n) ↔
      InU (dual K) (z i) (z j) (wal2 L R i j h) (p n) ∧ h ∈ inR (dual K) (z i) (z j) := by
    filter_upwards [hw, lk_ae I hK hR hij] with h h1 h2
    rw [h1, h2.iff]
    unfold InU
    rw [show (onSphere _ ⊆ onSphere _ ↔ _) from image_subset_image_iff OnePoint.coe_injective, ← ha, ← hm, ← hc n]
    exact ⟨fun ⟨b1, b2, b3⟩ => ⟨⟨b2, b3⟩, b1⟩, fun ⟨⟨b2, b3⟩, b1⟩ => ⟨b1, b2, b3⟩⟩
  have hnull := inR_null hk (hR.two i) (z j)
  have hEn := el_null E a m (c n)
  have hN : NullMeasurableSet {h | InU (dual K) (z i) (z j) (wal2 L R i j h) (p n)} (lawR (dual K) (z i) (z j)) := by
    refine (hEn.mono_ac Measure.restrict_le_self.absolutelyContinuous).congr ?_
    filter_upwards [ae_restrict_of_ae hEv, ae_restrict_mem₀ hnull] with h h1 h2
    exact propext (h1.trans (and_iff_left h2))
  have hμ : (lawR (dual K) (z i) (z j)).restrict {h | InU (dual K) (z i) (z j) (wal2 L R i j h) (p n)} = PL K q L' R' a m (c n) := by
    unfold lawR
    rw [Measure.restrict_restrict₀' hnull]
    exact Measure.restrict_congr_set (hEv.mono fun h h1 => propext h1.symm)
  refine ⟨hN, ?_⟩
  rw [hμ]
  have hac := pl_ac (K := K) (q := q) (L := L') (R := R') a m (c n)
  refine RMk.given_congr (env_len E a m (c n) c) ?_ ?_
  · filter_upwards [hac.ae_le hw, hac.ae_le hlow, hac.ae_le (ugm_ae E a m), ae_restrict_mem₀ hEn] with h h1 h2 g hE
    have hO : h ∈ Oth K q L' R' m (c n) a := ⟨g.first hE.1, fun e => g.nin (SphereTopology.isComp_subset (g.upp hE.1) (hE.2.2 (by
      rw [← e]; exact (g.first hE.1).2.2)))⟩
    refine Prod.ext (Prod.ext h1.symm ?_) (funext fun r => ?_)
    · show Lo K q L' R' m (c n) a h = low (hst K z L R h i j) (diskAt (dual K) (wal2 L R i j h).2 .left (z i - z j))
      rw [h2, h1, ← ha, ← hm]
      exact ite_eq_left hO
    · show Lo K q L' R' m (c n) (c r) h = if _ then low (hst K z L R h i j) _ else 0
      rw [h2, h1, ← hm, ← hc r, ← hc n]
      by_cases h3 : h ∈ Oth K q L' R' m (c n) (c r)
      · exact (ite_eq_left h3).trans (ite_eq_left (c := Atp K q L' R' m (c r) h ∧ _ ≠ _) h3).symm
      · exact (ite_eq_right h3).trans (ite_eq_right (c := Atp K q L' R' m (c r) h ∧ _ ≠ _) h3).symm
  · filter_upwards [hac.ae_le hw, hac.ae_le hlow] with h h1 h2
    show Lw K q L' R' m (c n) h = low (hst K z L R h i j) (lnA (dual K) (z j) (wal2 L R i j h).2 (p n))
    rw [h2, h1, ← hm, ← hc n]

end IGBlueprint.Lib.N50_2Fin
