import IGBlueprint.Lib.N48_3FinCelRec

/-!
# Node 48.3, the last clause: the record is read from the rays and the field off the component

The proofs of `N48_2FinRex` for a window `D` which is read from the rays and whose closure does not meet the past, the future and the exterior of the
disk: the past (`rd_pst`), the field off the disk (`rd_off`), the order of the marks (`rd_ord`) and the piece (`rd_aa`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Smp Good Ker Reads gfld recd Seen On sideStep measStep codeStep confineStep kernelStep curve_read side_read on_known)
open IGBlueprint.Lib.N34_5Fin hiding rec_ac
open IGBlueprint.Lib.N36_2Fin (swp)
open IGBlueprint.Lib.N36_2Fin.Fie (bas cutQ meas_cutQ cutQ_eq)

open IGBlueprint.Lib.N48_2Fin

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The record of the rays and the field off the window. -/
abbrev Zd {Y : Type} (K : ℝ) (L : ℕ → PlaneField → Ray) (i : ℕ) (Q : PlaneField → Y) (D : PlaneField → Window) : PlaneField → Y × Patch :=
  Rest Q D (gfld (dual K) (L i))

variable (E : Env K G F q L R) {b i m : ℕ} {Y : Type} [MeasurableSpace Y] {Q : PlaneField → Y} {D : PlaneField → Window}
include E

section
variable (hD : Recovers (plaw (sd (dual K))) Q D)
include hD

theorem zd_meas : AEMeasurable (Zd K L i Q D) (plaw (sd (dual K))) := N32_3FinSp.seen_aem (rest_read hD) (E.gf_meas i)

theorem zd_q : Recovers (plaw (sd (dual K))) (Zd K L i Q D) Q := N32_3FinSp.seen_fst (rest_read hD) (E.gf_meas i)

end

variable (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m)) (hD : Recovers (plaw (sd (dual K))) Q D)
  (hO : ∀ᵐ h ∂PE K b q L R i m, (ctr (dual K) h).openSide (q i) .left ≤ cls (D h) ∧
    (ctr (dual K) h).openSide (q m) .right ≤ cls (D h) ∧ cls ((lE K b q L R i h).window (q i)) ≤ cls (D h))
include hQ hD hO

/-- **The past of the mark.** -/
theorem rd_pst : Recovers (PE K b q L R i m) (Zd K L i Q D) (pst (dual K) q i) := by
  have hac := pe_ac' (K := K) (q := q) (L := L) (R := R) b i m
  have h1 : Recovers (plaw (sd (dual K))) (wal L R i) fun h => (ctr (dual K) h).openSide (q i) .left :=
    side_read E.flow E.ver ((E.base i).left i).2 ((E.base i).right i).2 sideStep measStep kernelStep .left
  have h2 := cut_rec ((zd_meas E (i := i) hD).mono_ac hac) (rec_ac (E.wal_i hQ) hac) (rec_ac (N30_4Fin.Recovers.trans (E.wal_i hQ) h1) hac)
    (hO.mono fun h h => h.1)
  exact N30_4Fin.Recovers.trans h2 (rec_ac (curve_read E.flow E.ver ((E.base i).left i).2 ((E.base i).right i).2 sideStep measStep codeStep confineStep
    IGBlueprint.Lib.N32_3FinSp.splitStep kernelStep .left) hac)

/-- **The field off the disk.** -/
theorem rd_off : Recovers (PE K b q L R i m) (Zd K L i Q D) (off (dual K) (q b) q L R i) := by
  have hac := pe_ac' (K := K) (q := q) (L := L) (R := R) b i m
  have h1 := (N36_2Fin.Fie.act_read (E.base b) E.ver (E.fine_ae b) i).2.1
  have h2 : Recovers (PE K b q L R i m) Q fun h => cls ((lE K b q L R i h).window (q i)) := by
    obtain ⟨a1, f, hf, hfe⟩ := rec_ac (N30_4Fin.Recovers.trans (E.wal_i hQ) h1) hac
    refine ⟨a1, cls ∘ f, meas_cls.comp hf, ?_⟩
    filter_upwards [hfe, E.pe_mem b i m] with h h3 h4
    show cls (f (Q h)) = _
    rw [h3]; unfold N36_2Fin.Fie.Bw; rw [ite_eq_left h4.1]; rfl
  obtain ⟨a1, f, hf, hfe⟩ := cut_rec ((zd_meas E (i := i) hD).mono_ac hac) (rec_ac (E.wal_i hQ) hac) h2 (hO.mono fun h h => h.2.2)
  exact ⟨a1, fun p => (f p).2, measurable_snd.comp hf, hfe.mono fun h h3 => congrArg Prod.snd h3⟩

/-- **The order of the marks after `m`.** -/
theorem rd_ord (hq : ∀ a, q a ∈ dyadicSeeds ⊤) (a a' : ℕ) : Recovers (PE K b q L R i m) (Zd K L i Q D)
    fun h => decide ((ctr (dual K) h).through (q m) < (ctr (dual K) h).through (q a) ∧ (ctr (dual K) h).through (q a) < (ctr (dual K) h).through (q a')) := by
  have hac := pe_ac' (K := K) (q := q) (L := L) (R := R) b i m
  have := E.prob
  have h1 : Recovers (plaw (sd (dual K))) (wal L R m) fun h => (ctr (dual K) h).openSide (q m) .right :=
    side_read E.flow E.ver ((E.base m).left m).2 ((E.base m).right m).2 sideStep measStep kernelStep .right
  have h2 := cut_rec ((zd_meas E (i := i) hD).mono_ac hac) (rec_ac (N30_4Fin.Recovers.pair (E.wal_m hQ) (E.gi_rec hQ)) hac)
    (rec_ac (N30_4Fin.Recovers.trans (E.wal_m hQ) h1) hac) (hO.mono fun h h => h.2.1)
  have h3 : Recovers (PE K b q L R i m) (Zd K L i Q D)
      (Seen (recd (L m) (R m)) (fun h => (ctr (dual K) h).openSide (q m) .right) (gfld (dual K) (L m))) := by
    refine N30_4Fin.Recovers.trans h2 ⟨(by obtain ⟨a1, f, hf, hfe⟩ := h2; exact (hf.comp_aemeasurable a1).congr hfe),
      fun p => (p.1.1, N48_1Fin.patchUp (fun n => (n : ℝ) * (sd (dual K)).r) (p.1.2, p.2)),
      (measurable_fst.comp measurable_fst).prodMk ((N48_1Fin.meas_patchUp _).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)), ae_of_all _ fun h => ?_⟩
    refine Prod.ext rfl ?_
    show (⟨_, shift (restrictField _ (shift h (((L i h).groundIndex : ℝ) * (sd (dual K)).r))) (((L m h).groundIndex - (L i h).groundIndex : ℤ) * (sd (dual K)).r)⟩ : Patch) =
      ⟨_, restrictField _ (shift h (((L m h).groundIndex : ℝ) * (sd (dual K)).r))⟩
    congr 1
    refine (N25_2.restrictField_shift _ _).symm.trans (congrArg _ ?_)
    rw [N25_2Pin.shift_shift]
    congr 1; push_cast; ring
  have h5 := (curve_read E.flow E.ver ((E.base m).left m).2 ((E.base m).right m).2 sideStep measStep codeStep confineStep N32_3FinSp.splitStep kernelStep .right).1
  have h4 := (N32_3Fin.known_iff_recovers h5).1 (on_known E.flow E.ver ((E.base m).left m).2 ((E.base m).right m).2 sideStep measStep confineStep
    N32_3FinSp.splitStep kernelStep .right (hq a) (hq a'))
  refine N30_4Fin.Recovers.trans h3 (rec_ac (N32_3Fin.recovers_ae h4 (ae_of_all _ fun _ => rfl) ?_) hac)
  filter_upwards [E.good m] with h g
  refine decide_eq_decide.2 ?_
  have hs : ∀ {x : ℂ}, x ∈ dyadicSeeds ⊤ → x ∈ N32_3Fin.seeds (q m) := fun hx => N32_3Fin.dy_sub _ hx
  exact and_congr (g.full.thru.lt _ Good.mem_z _ (hs (hq a))) (g.full.thru.lt _ (hs (hq a)) _ (hs (hq a')))

/-- **The piece.** -/
theorem rd_aa (hq : ∀ a, q a ∈ dyadicSeeds ⊤) : Recovers (PE K b q L R i m) (Zd K L i Q D) (AA K G b q L R i m) := by
  have hac := pe_ac' (K := K) (q := q) (L := L) (R := R) b i m
  have := E.prob
  let od' : PlaneField → ℕ → ℕ → Bool := fun h a a' =>
    decide ((ctr (dual K) h).through (q m) < (ctr (dual K) h).through (q a) ∧ (ctr (dual K) h).through (q a) < (ctr (dual K) h).through (q a'))
  let en : Walls → N28_2Fin.RayStd × N28_2Fin.RayStd := fun w => (N28_2Fin.encR w.1, N28_2Fin.encR w.2)
  have hen : Measurable en := (N28_2Fin.measurable_encR.comp measurable_fst).prodMk (N28_2Fin.measurable_encR.comp measurable_snd)
  have hZ := (zd_meas E (i := i) hD).mono_ac hac
  have r1 : Recovers (PE K b q L R i m) (Zd K L i Q D) od' :=
    N30_4FinJoi.recovers_pi hZ fun a => N30_4FinJoi.recovers_pi hZ fun a' => rd_ord E hQ hD hO hq a a'
  have r2 : Recovers (PE K b q L R i m) (Zd K L i Q D) fun h => en (wal L R i h) := by
    obtain ⟨a1, f, hf, hfe⟩ := rec_ac (N30_4Fin.Recovers.trans (zd_q E (i := i) hD) (E.wal_i hQ)) hac
    exact ⟨a1, en ∘ f, hen.comp hf, hfe.mono fun h h1 => congrArg en h1⟩
  have r3 := N30_4Fin.Recovers.pair r2 r1
  have hX : AEMeasurable (fun h => (en (wal L R i h), od' h)) (PE K b q L R i m) := by
    obtain ⟨a1, g, hg, hge⟩ := r3
    exact (hg.comp_aemeasurable a1).congr hge
  have hstd : N22_1Fin.StdAe (PE K b q L R i m) := by
    obtain ⟨S, x, y, c, d, h1, h2, h3⟩ := N32_3Fin.std_plaw (dual K)
    exact ⟨S, x, y, c, d, h1, h2, hac.ae_le h3⟩
  refine N30_4Fin.Recovers.trans r3 (N32_3Fin.recovers_std hstd hX (E.aa_meas b i m)
    (D := {h | Sc (dual K) q (q b) (L · h) (R · h) (ctr (dual K) h) i m (lE K b q L R i h) (cB K G b q L R i h) (lb (lE K b q L R i h) (q i) (q m)) ∧
      (∀ n, (wal L R i h).1 n ∈ N22_1Fin.Good) ∧ ∀ n, (wal L R i h).2 n ∈ N22_1Fin.Good}) ?_ ?_)
  · filter_upwards [E.pe_sc b i m, hac.ae_le (E.wal_good i)] with h a1 a2 using ⟨a1, a2⟩
  · rintro x ⟨S, x3, x4⟩ y ⟨S₁, y3, y4⟩ hxy
    obtain ⟨e1, e2⟩ := Prod.mk.inj hxy
    obtain ⟨e5, e6⟩ := Prod.mk.inj e1
    have hw : wal L R i x = wal L R i y := by
      refine Prod.ext ?_ ?_
      · have := congrArg N28_2Fin.decR e5
        rwa [N28_2Fin.decR_encR x3, N28_2Fin.decR_encR y3] at this
      · have := congrArg N28_2Fin.decR e6
        rwa [N28_2Fin.decR_encR x4, N28_2Fin.decR_encR y4] at this
    have hl := lE_eq (K := K) (b := b) (q := q) hw
    have hC : ∀ a a', ((ctr (dual K) x).through (q m) < (ctr (dual K) x).through (q a) ∧ (ctr (dual K) x).through (q a) < (ctr (dual K) x).through (q a')) ↔
        ((ctr (dual K) y).through (q m) < (ctr (dual K) y).through (q a) ∧ (ctr (dual K) y).through (q a) < (ctr (dual K) y).through (q a')) := fun a a' =>
      decide_eq_decide.1 (congrFun (congrFun e2 a) a')
    have later : ∀ {L' R' : ℕ → Ray} {c : Contour}, Geo (dual K) q L' R' c → ∀ a, ∃ a', c.through (q a) < c.through (q a') := fun {L' R' c} G₀ a => by
      obtain ⟨e, e', W, F₀, -, -⟩ := G₀.world
      obtain ⟨u, -, w, ⟨a', rfl⟩, -, -, -, h⟩ := farStep _ e e' _ W (range q) subset_rfl S.sites.dense.1 (q a) (mem_range_self a) 0
      exact ⟨a', (F₀.thru.lt _ (mem_range_self a) _ (mem_range_self a')).1 h⟩
    unfold AA
    rw [← hl] at S₁ ⊢
    refine piece_eq S S₁ (fun a _ => ⟨fun h => ?_, fun h => ?_⟩) fun a ha a' ha' => ?_
    · obtain ⟨a', h1⟩ := later S.geo a
      exact ((hC a a').1 ⟨h, h1⟩).1
    · obtain ⟨a', h1⟩ := later S₁.geo a
      exact ((hC a a').2 ⟨h, h1⟩).1
    · exact ⟨fun h => ((hC a' a).1 ⟨ha'.2, h⟩).2, fun h => by
        obtain ⟨a'', h1⟩ := later S.geo a'
        exact ((hC a' a).2 ⟨((hC a' a'').1 ⟨ha'.2, h1⟩).1, h⟩).2⟩

end IGBlueprint.Lib.N48_3Fin
