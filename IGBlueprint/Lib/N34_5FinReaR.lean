import IGBlueprint.Lib.N34_5FinReaC

/-!
# Node 34.5, step `ReadStep`, second part: the clock and the record of the chain are read from the past
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin.Rea

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5FinPrj
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)
open IGBlueprint.Lib.N34_5Fin.Edg (lev_aem)
open IGBlueprint.Lib.N22_1Fin (measurable_fracTurn)

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {e : PlaneField → Inward} {g : ℕ → PlaneField → ℤ}

theorem frac_turn (x : ℝ) (m : ℤ) : fracTurn (x + m * fullTurn) = fracTurn x :=
  congrArg Complex.arg (N34_5FinDsk.cis_turn x m)

/-- A path with a measurable version is read from the past. -/
theorem read_fun (hs : SameStep) (S : Setup k u q L R e g) (j : ℕ) {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] {f : PlaneField → ℝ → Y} {f' : PlaneField × ℝ → Y} (hf : Measurable f') (hfe : ∀ᵐ h ∂lawAt k u q j, ∀ t, f h t = f' (h, t))
    (h : ∀ h h' a m, Good k u q L R e g j h → Good k u q L R e g j h' → Twin k u q L R e g j h h' a m → f h = f h') :
    Recovers (lawAt k u q j) (pst k q j) f := by
  refine recovers_fun (a := id) (b := id) measurable_id measurable_id (fun _ => rfl) (std_at j) (pst_aem S j) hf hfe (good_ae S j) ?_
  intro x hx y hy hxy t
  obtain ⟨a, m, T⟩ := same_at hs S hx hy hxy
  rw [h x y a m hx hy T]

theorem Twin.unclk {j : ℕ} {h h' : PlaneField} {a : ℝ} {m : ℤ} (T : Twin k u q L R e g j h h' a m) (H : Good k u q L R e g j h)
    (H' : Good k u q L R e g j h') (x : ℝ) :
    clk (ctr k h') (tm k q j h') = clk (ctr k h) (tm k q j h) ∧
      N34_5Fin.unclk (ctr k h) (min (clk (ctr k h) (tm k q j h)) x) ≤ tm k q j h ∧
      N34_5Fin.unclk (ctr k h') (min (clk (ctr k h') (tm k q j h')) x) =
        N34_5Fin.unclk (ctr k h) (min (clk (ctr k h) (tm k q j h)) x) + a := by
  have h1 : ∀ t ≤ tm k q j h, (ctr k h').η (t + a) = (ctr k h).η t := fun t ht => (T.path t ht).1
  have h2 : clk (ctr k h') (tm k q j h') = clk (ctr k h) (tm k q j h) := by rw [T.time]; exact clk_shift h1 le_rfl
  rw [h2]
  exact ⟨rfl, unclk_shift H.area H'.area h1 (min_le_left _ _)⟩

/-- **The second part.** -/
theorem read_two (hs : SameStep) (S : Setup k u q L R e g) (j : ℕ) : Recovers (lawAt k u q j) (pst k q j)
    (fun h => (clk (ctr k h) (tm k q j h), (sph (ctr k h) (e h)).record (clk (ctr k h) (tm k q j h)))) := by
  have := fin_at S j
  obtain ⟨W, hW, hWe⟩ := exists_unclk S j
  have hl := (lev_aem S j).mono_ac (law_ac (k := k) (u := u) (q := q) j)
  have r1 : Recovers (lawAt k u q j) (pst k q j) fun h => clk (ctr k h) (tm k q j h) := by
    refine N32_3Fin.recovers_std (std_at j) (pst_aem S j) (clk_aem S j) (good_ae S j) ?_
    intro h H h' H' he
    obtain ⟨a, m, T⟩ := same_at hs S H H' he
    exact (T.unclk H H' 0).1.symm
  have r2 : Recovers (lawAt k u q j) (pst k q j) fun h x =>
      ((e h).η (N34_5Fin.unclk (ctr k h) (min (clk (ctr k h) (tm k q j h)) x)),
        (e h).A (N34_5Fin.unclk (ctr k h) (min (clk (ctr k h) (tm k q j h)) x))) := by
    refine read_fun hs S j (f' := fun p => ((e p.1).η (W p), (e p.1).A (W p)))
      ((S.mble.η.comp (measurable_fst.prodMk hW)).prodMk (S.mble.A.comp (measurable_fst.prodMk hW))) ?_ ?_
    · filter_upwards [hWe] with h h1 x
      simp only [h1]
    · intro h h' a m H H' T
      funext x
      obtain ⟨-, h2, h3⟩ := T.unclk H H' x
      rw [h3]
      refine Prod.ext ?_ (T.path _ h2).2.symm
      show (e h).η _ = (e h').η _
      have hI : N34_5Fin.unclk (ctr k h) (min (clk (ctr k h) (tm k q j h)) x) ∈ (e h).I := by
        rw [H.fine.contour.1]; exact lt_of_le_of_lt h2 H.act
      have hI' : N34_5Fin.unclk (ctr k h) (min (clk (ctr k h) (tm k q j h)) x) + a ∈ (e h').I := by
        rw [H'.fine.contour.1]
        refine lt_of_le_of_lt (b := (ctr k h').through (q j)) ?_ H'.act
        rw [show (ctr k h').through (q j) = tm k q j h + a from T.time]
        exact add_le_add_left (a := a) h2
      rw [H.fine.contour.2.1 _ hI, H'.fine.contour.2.1 _ hI', (T.path _ h2).1]
  have r3 := read_path hs S j N2_3.measurable_wcode N2_3.measurable_wdec N2_3.wdec_wcode (f := fun h => (e h).U) S.mble.U
    fun h h' a m _ _ T s hs => ((T.chain s hs).1).symm
  have r4 : Recovers (lawAt k u q j) (pst k q j) fun h x =>
      ((e h).w (min (lev k q e j h) x) - ((e h).w (lev k q e j h) - fracTurn ((e h).w (lev k q e j h))),
        (e h).v (min (lev k q e j h) x) - ((e h).w (lev k q e j h) - fracTurn ((e h).w (lev k q e j h)))) := by
    have m0 : Measurable fun p : PlaneField × ℝ => hl.mk _ p.1 := hl.measurable_mk.comp measurable_fst
    have m1 : Measurable fun p : PlaneField × ℝ => (p.1, min (hl.mk _ p.1) p.2) := measurable_fst.prodMk (m0.min measurable_snd)
    have m2 : Measurable fun p : PlaneField × ℝ => (e p.1).w (hl.mk _ p.1) := S.mble.w.comp (measurable_fst.prodMk m0)
    have m3 := m2.sub (measurable_fracTurn.comp m2)
    refine read_fun hs S j (f' := fun p => ((e p.1).w (min (hl.mk _ p.1) p.2) - ((e p.1).w (hl.mk _ p.1) - fracTurn ((e p.1).w (hl.mk _ p.1))),
      (e p.1).v (min (hl.mk _ p.1) p.2) - ((e p.1).w (hl.mk _ p.1) - fracTurn ((e p.1).w (hl.mk _ p.1)))))
      (((S.mble.w.comp m1).sub m3).prodMk ((S.mble.v.comp m1).sub m3)) ?_ ?_
    · filter_upwards [hl.ae_eq_mk] with h h1 x
      simp only [← h1]
    · intro h h' a m H H' T
      funext x
      rw [T.lev]
      obtain ⟨-, i1, i2⟩ := T.chain _ (min_le_left (lev k q e j h) x)
      obtain ⟨-, i3, -⟩ := T.chain _ le_rfl
      rw [i1, i2, i3, frac_turn]
      refine Prod.ext ?_ ?_
      · show _ - _ = _ - _; ring
      · show _ - _ = _ - _; ring
  have r5 := Recovers.pair r1 (Recovers.pair r2 (Recovers.pair r3 r4))
  have hm : Measurable fun y : ℝ × (ℝ → ℂ × ℝ) × (ℝ → Window) × (ℝ → ℝ × ℝ) =>
      (y.1, (fun x => (y.2.1 x).1), (fun x => (y.2.1 x).2), y.2.2.1, (fun x => (y.2.2.2 x).1), fun x => (y.2.2.2 x).2) := by
    fun_prop
  refine rec_congr (rec_comp r5 hm) (ae_of_all _ fun _ => rfl) ?_
  filter_upwards [good_ae S j] with h H
  have h1 : (sph (ctr k h) (e h)).A (clk (ctr k h) (tm k q j h)) = lev k q e j h := by
    show (e h).A (N34_5Fin.unclk _ (clk _ _)) = _
    rw [unclk_clk H.area]; rfl
  unfold Inward.record
  simp only [h1]
  rfl

end IGBlueprint.Lib.N34_5Fin.Rea
