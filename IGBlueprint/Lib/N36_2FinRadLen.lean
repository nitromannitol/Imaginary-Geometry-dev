import IGBlueprint.Lib.N36_2FinRadDet
import IGBlueprint.Lib.N34_5FinAsmO

/-!
# Node 36.2, `RadStep`: the match at the disk of a mark, almost surely

`len_match`: for a sample with all properties `Base` and a chain `e` with the property `atEarlierVisit` of 34.5, the match holds at
the disk `len` of each mark which is visited before the target. The turn in the word of 34.5 is compared with the turn of the lens by
the law of the field of the disk (`turn_zero`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin.Rad

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin hiding fld
open IGBlueprint.Lib.N28_4Fin (plaw sd)
open IGBlueprint.Lib.N34_5FinDsk (Psi Tt wd Kk exists_marks fin_lawAt prob_plain given_push fx fx_eq)

variable {K : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

theorem oi_eq (hK : 0 < K) : ordinaryInversion (dual K) = ⟨K, K - 6, 0⟩ := by
  unfold ordinaryInversion; rw [N18_1Fin.dual_dual hK]

/-- The argument of the lens at the marked point. -/
def tt (l : Lens) (a : ℂ) : ℝ := (l.liftMap a).im + l.argument a + π / 2

/-- The marked point and the turn as a pair of angles. -/
def ang (c : ℂ × ℝ × ℝ) : ℝ × ℝ := (c.2.1, (fx c.1).arg)

theorem meas_ang : Measurable ang :=
  measurable_snd.fst.prodMk (Complex.measurable_arg.comp (N34_5FinDsk.measurable_fx.comp measurable_fst))

section
variable {e : PlaneField → Inward} {j : ℕ}

/-- What is known at one field. -/
structure Mk (K : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (e : PlaneField → Inward) (j : ℕ) (h : PlaneField) (a : ℂ) : Prop where
  val : (len (dual K) u q L R j h).valid
  nrm : normalizedDisk ((e h).U (lev (dual K) q e j h)) (lev (dual K) q e j h) ((e h).f (lev (dual K) q e j h))
  ide : (e h).identifies (lev (dual K) q e j h) (q j) u (len (dual K) u q L R j h)
  mem : a ∈ H
  crd : (len (dual K) u q L R j h).chartAt (q j) (pt a) = pt u

theorem Mk.turn {h : PlaneField} {a : ℂ} (M : Mk K u q L R e j h a) (i : ℤ) : ∃ n : ℤ,
    (e h).v (lev (dual K) q e j h) + i * fullTurn = tt (len (dual K) u q L R j h) a + 2 * π * n := by
  obtain ⟨-, -, h3, -⟩ := N34_5FinDsk.ident_coord (θ := tt _ a) M.val M.nrm M.ide M.mem M.crd rfl
  obtain ⟨m, hm⟩ := N27_3Fin.argOf_diff (N34_5FinDsk.argOf_cis ((e h).v (lev (dual K) q e j h))) (h3 ▸ N34_5FinDsk.argOf_cis (tt _ a))
  have hm : (e h).v (lev (dual K) q e j h) - tt (len (dual K) u q L R j h) a = m * (2 * π) := hm
  refine ⟨m + i, ?_⟩
  push_cast
  show _ + (i : ℝ) * (2 * π) = _
  linarith

theorem turn_exists (K : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (e : PlaneField → Inward) (j : ℕ) (i : PlaneField → ℤ)
    (h : PlaneField) : ∃ n : ℤ, ∀ a, Mk K u q L R e j h a →
      (e h).v (lev (dual K) q e j h) + i h * fullTurn = tt (len (dual K) u q L R j h) a + 2 * π * n := by
  by_cases hM : ∃ a, Mk K u q L R e j h a
  · obtain ⟨a, M⟩ := hM
    obtain ⟨n, hn⟩ := M.turn (i h)
    refine ⟨n, fun a' M' => ?_⟩
    have e1 := (N34_5FinDsk.det_facts (θ := tt _ a) M.val M.nrm M.ide M.mem M.crd rfl)
    have e2 := (N34_5FinDsk.det_facts (θ := tt _ a') M'.val M'.nrm M'.ide M'.mem M'.crd rfl).2.1
    rw [e1.1 M'.mem M.mem (e2.trans e1.2.1.symm)]; exact hn
  · exact ⟨0, fun a M => absurd ⟨a, M⟩ hM⟩

/-- The field of the disk of the chain. -/
def dfl (K : ℝ) (u : ℂ) (q : ℕ → ℂ) (L : ℕ → PlaneField → Ray) (e : PlaneField → Inward) (j : ℕ) (h : PlaneField) : DiskField :=
  (e h).diskField (ordinaryInversion (dual K)) (lev (dual K) q e j h) (N34_5Fin.fld (dual K) u L j h)

theorem rcw_mem (θ : ℝ) {α : ℝ} (h : α ∈ Ioo 0 π) : rcw θ α K ∈ Rcp (K - 6) :=
  mem_rcp ⟨by linarith [h.1], by linarith [h.2]⟩

theorem arg_mem {a : ℂ} (h : a ∈ H) : a.arg ∈ Ioo 0 π := N9_5Fin.arg_pos h

/-- The law of the field given the angles. -/
theorem mark_law (hK : 4 < K) (B : Base (dual K) u q L R) (j : ℕ) {c : Walls → ℂ × ℝ × ℝ} (hc : Measurable c)
    (hta : ∀ᵐ h ∂lawAt (dual K) u q j, ∀ a, Mk K u q L R e j h a →
      ang (c (wal L R j h)) = (tt (len (dual K) u q L R j h) a, a.arg) ∧
      Tt (dual K) (((c (wal L R j h)).1, (c (wal L R j h)).2.1), (len (dual K) u q L R j h).unsigned (dual K) (q j) (sec (dual K) L j h)) =
        dfl K u q L e j h) (hmk : ∀ᵐ h ∂lawAt (dual K) u q j, ∃ a, Mk K u q L R e j h a) :
    Given (lawAt (dual K) u q j) (fun h => ang (c (wal L R j h))) (dfl K u q L e j)
      fun p => gffLaw dWin ((rcw p.1 p.2 K).harmonic K (cc K)) := by
  have hK0 : 0 < K := by linarith
  have hk : 0 < dual K := div_pos (by norm_num) hK0
  have := fin_lawAt B j
  have := prob_plain (dual K)
  have hG := (B.cells j u).2.2
  rw [← N34_5FinPrj.lawAt_eq B j] at hG
  have hc1 : Measurable fun x : Walls => ((c x).1, (c x).2.1) := hc.fst.prodMk hc.snd.fst
  have hc2 : Measurable fun x : Walls × Curve × Patch => ((c x.1).1, (c x.1).2.1) := hc1.comp measurable_fst
  have h1 := given_push hG hc2 (N34_5FinDsk.meas_Tt (dual K)) (K := fun y => Kk (dual K) (wd (dual K) y))
    (ae_of_all _ fun x => N34_5FinDsk.Kk_wd hk _) (N34_5FinDsk.meas_Kk (dual K)) (ae_of_all _ fun x => N34_5FinDsk.prob_Kk hk _)
  have hd : dual (dual K) = K := N18_1Fin.dual_dual hK0
  have hwd : ∀ y : ℂ × ℝ, wd (dual K) y = rcw y.2 (fx y.1).arg K := fun y => by
    unfold wd rcw; rw [oi_eq hK0]
  have hKk : ∀ a, Kk (dual K) a = gffLaw dWin (a.harmonic K (cc K)) := fun a => by
    unfold Kk; rw [show (ordinaryInversion (dual K)).q = K from hd]; rfl
  simp only [hKk, hwd] at h1
  have hw' : Measurable fun p : ℝ × ℝ => rcw p.1 p.2 K :=
    (N20_0.measurable_reciprocalWord (K - 6)).comp ((by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + 2 * p.2).prodMk measurable_fst)
  refine given_word (K := fun a => gffLaw dWin (a.harmonic K (cc K))) (D := Rcp (K - 6)) (meas_rcp _) (kern_gff _ _ _ hK0)
    (w := fun x : Walls × Curve × Patch => rcw (c x.1).2.1 (fx (c x.1).1).arg K) (w' := fun p : ℝ × ℝ => rcw p.1 p.2 K) hw' h1
    ⟨h1.1, _, (meas_ang.comp hc).comp measurable_fst, ae_of_all _ fun _ => rfl⟩ ?_ (ae_of_all _ fun _ => rfl) ?_
  · filter_upwards [hta, hmk] with h h2 ⟨a, M⟩
    exact (h2 a M).2
  · filter_upwards [hta, hmk] with h h2 ⟨a, M⟩
    rw [(h2 a M).1]; exact rcw_mem _ (arg_mem M.mem)

/-- The law of the path and the field given the angles and the marks. -/
theorem past_law (hK : 4 < K) {Q : Measure PlaneField} {c : Walls → ℂ × ℝ × ℝ} (hc : Measurable c) {t : PlaneField → ℝ × ℝ}
    (ht : ∀ h, t h = ang (c (wal L R j h))) {A : PlaneField → Curve} {A' : PlaneField → Window × SphereMap × ℝ}
    {A'' : PlaneField → ℝ × (ℝ → Window) × (ℝ → CircleWord)} {O : PlaneField → Patch} {v w : PlaneField → ℝ} {X : PlaneField → DiskPair}
    (h : Given Q (fun h => (A h, (wal L R j h, A' h, A'' h), O h, CircleWord.reciprocal (w h) (v h) (ordinaryInversion (dual K)).ρ)) X
      fun y => diskK (ordinaryInversion (dual K)).q 0 ((ordinaryInversion (dual K)).C + (ordinaryInversion (dual K)).P) y.2.2.2)
    (hm : ∀ᵐ h ∂Q, CircleWord.reciprocal (w h) (v h) (K - 6) ∈ Rcp (K - 6)) :
    Given Q (fun h => (t h, (v h, w h))) X fun p => diskK K 0 (cc K) (CircleWord.reciprocal p.2.2 p.2.1 (K - 6)) := by
  have hK0 : 0 < K := by linarith
  have hd : dual (dual K) = K := N18_1Fin.dual_dual hK0
  rw [show (ordinaryInversion (dual K)).q = K from hd, show (ordinaryInversion (dual K)).ρ = K - 6 by rw [oi_eq hK0]] at h
  have hw' : Measurable fun p : (ℝ × ℝ) × ℝ × ℝ => CircleWord.reciprocal p.2.2 p.2.1 (K - 6) :=
    (N20_0.measurable_reciprocalWord (K - 6)).comp (measurable_snd.snd.prodMk measurable_snd.fst)
  refine given_word (K := diskK K 0 (cc K)) (D := Rcp (K - 6)) (meas_rcp _) (kern_diskK _ _ _ _ hK0)
    (w := fun y : Curve × (Walls × (Window × SphereMap × ℝ) × ℝ × (ℝ → Window) × (ℝ → CircleWord)) × Patch × CircleWord => y.2.2.2) (w' := fun p : (ℝ × ℝ) × ℝ × ℝ => CircleWord.reciprocal p.2.2 p.2.1 (K - 6)) hw' h ?_
    (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl) hm
  refine ⟨h.1, fun y => (ang (c y.2.1.1), (RMk.headV y.2.2.2, y.2.2.2.w)), ?_, ae_of_all _ fun h => ?_⟩
  · exact ((meas_ang.comp hc).comp measurable_snd.fst.fst).prodMk
      ((RMk.measurable_headV.comp measurable_snd.snd.snd).prodMk (measurable_wordW.comp measurable_snd.snd.snd))
  · exact Prod.ext (ht h).symm rfl

/-- **The match at the disk of a mark.** -/
theorem len_match (hK : 4 < K) (B : Base (dual K) u q L R) (hN : ∀ᵐ h ∂plaw (sd (dual K)), (e h).chain) (j : ℕ)
    (hE : atEarlierVisit (plaw (sd (dual K))) (dual K) (q j) u id (L j) (R j) e) : ∀ᵐ h ∂lawAt (dual K) u q j,
      ∀ a, At (len (dual K) u q L R j h) (q j) u a →
        Match K (e h) (lev (dual K) q e j h) (q j) u a (len (dual K) u q L R j h) (-(len (dual K) u q L R j h).unsigned (dual K) (q j) (sec (dual K) L j h)) := by
  have hK0 : 0 < K := by linarith
  have hk : 0 < dual K := div_pos (by norm_num) hK0
  obtain ⟨E1, i, -, E3⟩ := hE
  have := fin_lawAt B j
  have := prob_plain (dual K)
  -- the marks at one field
  have hmk : ∀ᵐ h ∂lawAt (dual K) u q j, ∃ a, Mk K u q L R e j h a := by
    filter_upwards [E1, (law_ac (k := dual K) (u := u) (q := q) j).ae_le hN] with h h1 h2
    obtain ⟨h3, h4, h5⟩ := h1
    have h6 : pt u ∈ (len (dual K) u q L R j h).chartAt (q j) '' half := by
      rw [N34_5FinPrj.img_window (l := len (dual K) u q L R j h) h3.1.1 (q j)]; exact mem_image_of_mem pt h4
    obtain ⟨_, ⟨a, ha, rfl⟩, he⟩ := h6
    exact ⟨a, h3.1.1, h2.2.2.2.1 _, h5, ha, he⟩
  obtain ⟨c, hc, hce⟩ := exists_marks B j
  set t : PlaneField → ℝ × ℝ := fun h => ang (c (wal L R j h)) with ht
  -- the angles at one field
  have hta : ∀ᵐ h ∂lawAt (dual K) u q j, ∀ a, Mk K u q L R e j h a → t h = (tt (len (dual K) u q L R j h) a, a.arg) ∧
      Tt (dual K) (((c (wal L R j h)).1, (c (wal L R j h)).2.1), (len (dual K) u q L R j h).unsigned (dual K) (q j) (sec (dual K) L j h)) =
        dfl K u q L e j h := by
    filter_upwards [hce] with h h1 a M
    obtain ⟨h2, h3, -, -⟩ := N34_5FinDsk.det_facts (θ := tt _ a) M.val M.nrm M.ide M.mem M.crd rfl
    have h4 := h1 a M.mem M.val h2 h3
    have h5 := N34_5FinDsk.disk_eq (θ := tt _ a) M.val M.nrm M.ide M.mem M.crd rfl hk (sec (dual K) L j h)
    refine ⟨?_, ?_⟩
    · show ang (c (wal L R j h)) = _
      rw [h4]; unfold ang; simp only [fx_eq M.mem]; rfl
    · rw [h4]
      refine Eq.trans ?_ h5.symm
      show Psi (dual K) (fx a) _ _ = _
      rw [fx_eq M.mem]; rfl
  choose n hn using turn_exists K u q L R e j i
  have hA := mark_law hK B j hc hta hmk
  -- the law given the past
  set S : PlaneField → (ℝ × ℝ) × ℝ × ℝ := fun h => (t h, ((e h).v (lev (dual K) q e j h) + i h * fullTurn,
    (e h).w (lev (dual K) q e j h) + i h * fullTurn)) with hS
  have hwo : ∀ᵐ h ∂lawAt (dual K) u q j, CircleWord.reciprocal (S h).2.2 (S h).2.1 (K - 6) = rcw (S h).2.1 (t h).2 K ∧ (t h).2 ∈ Ioo 0 π ∧
      (S h).2.1 = (t h).1 + 2 * π * n h := by
    filter_upwards [hta, hmk] with h h2 ⟨a, M⟩
    have h3 := (N34_5FinDsk.det_facts (θ := tt _ a) M.val M.nrm M.ide M.mem M.crd rfl).2.2.1
    have h4 := (h2 a M).1
    refine ⟨?_, ?_, ?_⟩
    · unfold rcw
      rw [h4]
      show CircleWord.reciprocal ((e h).w _ + i h * fullTurn) ((e h).v _ + i h * fullTurn) _ =
        CircleWord.reciprocal ((e h).v _ + i h * fullTurn + 2 * a.arg) _ _
      rw [h3]; congr 1; ring
    · rw [h4]; exact arg_mem M.mem
    · rw [h4]; exact hn h a M
  have hw' : Measurable fun p : (ℝ × ℝ) × ℝ × ℝ => CircleWord.reciprocal p.2.2 p.2.1 (K - 6) :=
    (N20_0.measurable_reciprocalWord (K - 6)).comp (measurable_snd.snd.prodMk measurable_snd.fst)
  have hE : Given (lawAt (dual K) u q j) S (fun h => ((e h).future (lev (dual K) q e j h) (i h), dfl K u q L e j h))
      fun p => diskK K 0 (cc K) (CircleWord.reciprocal p.2.2 p.2.1 (K - 6)) := past_law hK hc (t := t) (fun _ => rfl) E3 (hwo.mono fun h h1 => by
    show CircleWord.reciprocal (S h).2.2 (S h).2.1 (K - 6) ∈ _
    rw [h1.1]; exact rcw_mem _ h1.2.1)
  have hZ : Given (lawAt (dual K) u q j) S (dfl K u q L e j)
      fun p => (diskK K 0 (cc K) (CircleWord.reciprocal p.2.2 p.2.1 (K - 6))).map Prod.snd := N73_1Fin.given_map_right hE (measurable_snd (α := Radial) (β := DiskField))
  have h0 : ∀ᵐ h ∂lawAt (dual K) u q j, n h = 0 := by
    refine turn_zero hK (t := t) hA hZ measurable_id measurable_fst (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
      (ae_of_all _ fun _ => rfl) ?_
    filter_upwards [hwo] with h h1
    show (diskK K 0 (cc K) (CircleWord.reciprocal (S h).2.2 (S h).2.1 (K - 6))).map Prod.snd = _
    rw [h1.1, h1.2.2]
    exact ((RepDisk.diskKernels_diskK (b := 0) (C := cc K) hK0).2 _ (ordered_rcw h1.2.1)).1.2
  have hR : ∀ᵐ h ∂lawAt (dual K) u q j, Rd K (((S h).2.1, (t h).2), ((e h).future (lev (dual K) q e j h) (i h), dfl K u q L e j h)) := by
    have hm : Measurable fun z : ((ℝ × ℝ) × ℝ × ℝ) × DiskPair => (((z.1.2.1, z.1.1.2), z.2) : (ℝ × ℝ) × DiskPair) :=
      (measurable_fst.snd.fst.prodMk measurable_fst.fst.snd).prodMk measurable_snd
    refine N8_1Fin.ae_of_given hE (E := (fun z => (((z.1.2.1, z.1.1.2), z.2) : (ℝ × ℝ) × DiskPair)) ⁻¹' {p | Rd K p}) (hm (meas_rd hK0)) ?_
    filter_upwards [hwo] with h h1
    show ∀ᵐ y ∂diskK K 0 (cc K) (CircleWord.reciprocal (S h).2.2 (S h).2.1 (K - 6)), Rd K (((S h).2.1, (t h).2), y)
    rw [h1.1]
    exact ae_rd hK h1.2.1
  filter_upwards [hmk, hta, hR, h0, hwo] with h ⟨a₀, M₀⟩ h2 h3 h4 h5 a ha
  have M : Mk K u q L R e j h a := ⟨M₀.val, M₀.nrm, M₀.ide, ha.1, ha.2⟩
  have h6 := (h2 a M).1
  have h7 : (S h).2.1 = tt (len (dual K) u q L R j h) a := by
    rw [h5.2.2, h4, h6]; push_cast; ring
  have h8 : (t h).2 = a.arg := by rw [h6]
  rw [h7, h8] at h3
  exact match_of hK M.val M.nrm M.ide M.mem M.crd rfl _ h7 h3
end

end IGBlueprint.Lib.N36_2Fin.Rad
