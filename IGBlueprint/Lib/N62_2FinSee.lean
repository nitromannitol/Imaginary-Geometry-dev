import IGBlueprint.Lib.N62_2FinMob
import IGBlueprint.Lib.N43_6FinSee

/-!
# Node 62.2: the terminal index of a ray which sees a landing ray

`seen_index`: if the ray `g` from `z` is the image under `mob` of a ray `g'` which lands at `x` with terminal index `j` and stays in the
window `A`, then `g` lands at the image of `x`, with terminal index `j + n`, where `n` is the number of turns of the lift.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (LogArc Sees)
open IGBlueprint.Lib.N28_2Fin (Fine low_alive)
open IGBlueprint.Lib.N25_6Fin (Alive posAt endTime_alive late_mem)
open IGBlueprint.Lib.N27_1Q13 (im_close secants_clock above late_basis log_diff)

local notation "V₀" => around hWin Complex.I

theorem seen_index {k θ y q t x : ℝ} {z : ℂ} {g' g : Ray} {A : Window} {n j : ℤ} (hy : 0 < y) (hz : z = q + y * Complex.I)
    (hg : Fine V₀ g') (hγ : Fine (around hWin z) g) (hA : A ≤ hWin) (hAI : Complex.I ∈ points A) (hAs : IsSimplyConnected (points A))
    (hstay : ∀ s ∈ Alive V₀ g', (Passage.ray hWin Complex.I g' k 0).pos s ∈ points A) (hx : 0 < 1 - t * x)
    (hterm : (Passage.ray hWin Complex.I g' k 0).terminalIndex x j) (hsee : Sees k hWin z θ A (mob q y t) (turn t n) g' g) :
    (Passage.ray hWin z g k θ).terminalIndex (q + y * ((x + t) / (1 - t * x))) (j + n) := by
  obtain ⟨hpos, hterm⟩ := hterm
  set m := Passage.ray hWin Complex.I g' k 0 with hm
  set b := Passage.ray hWin z g k θ with hb
  set J := Alive V₀ g' with hJ
  set v := deck 0 ∘ Ray.logPath V₀ g' with hv
  set w := deck 0 ∘ Ray.logPath (around hWin z) g with hw
  set X : ℝ := q + y * ((x + t) / (1 - t * x)) with hX
  have hXe : mob q y t (x : ℂ) = (X : ℂ) := mob_real q y t x
  have hvA : LogArc J v := hg.logArc 0
  have hwA : LogArc (Alive (around hWin z) g) w := hγ.logArc 0
  have hn : J.Nonempty := ⟨_, endTime_alive 0⟩
  have hn' : (Alive (around hWin z) g).Nonempty := ⟨_, endTime_alive 0⟩
  have hNB := N27_1Q13.late_neBot hvA.op hn
  have hme : ∀ s, m.pos s = Complex.exp (v s) + Complex.I := fun s => rfl
  have hexp : ∀ s, Complex.exp (v s) = m.pos s - Complex.I := fun s => by rw [hme]; ring
  have hmH : ∀ s ∈ J, m.pos s ∈ H := fun s hs => hA (hstay s hs)
  have hJe : {s | s ∈ m.I ∧ ∀ r ≤ s, m.pos r ∈ points A} = J := by
    ext s
    exact ⟨fun h => h.1, fun h => ⟨h, fun r hr => hstay r (low_alive h hr)⟩⟩
  obtain ⟨ω, o1, o2, o3, o4, o5, G, G1, G2, G3, G4⟩ := hsee
  change StrictMonoOn ω {s | s ∈ m.I ∧ ∀ r ≤ s, m.pos r ∈ points A} at o1
  change ContinuousOn ω {s | s ∈ m.I ∧ ∀ r ≤ s, m.pos r ∈ points A} at o2
  change ∀ s ∈ {s | s ∈ m.I ∧ ∀ r ≤ s, m.pos r ∈ points A}, ω s ∈ Alive (around hWin z) g at o4
  change ∀ s ∈ {s | s ∈ m.I ∧ ∀ r ≤ s, m.pos r ∈ points A}, b.pos (ω s) = mob q y t (m.pos s) at o5
  change ∀ s ∈ {s | s ∈ m.I ∧ ∀ r ≤ s, m.pos r ∈ points A},
    Ray.logPath (around hWin z) g (ω s) = Ray.logPath V₀ g' s + G (m.pos s) at G4
  rw [hJe] at o1 o2 o4 o5 G4
  have hlateJ : ∀ᶠ s in late J, s ∈ J := by
    obtain ⟨s, hs⟩ := hn
    exact mem_of_superset (late_mem hs) inter_subset_left
  have hxd : den t (x : ℂ) ≠ 0 := by rw [den_real]; exact Complex.ofReal_ne_zero.2 hx.ne'
  have hblim : Tendsto (fun s => b.pos (ω s)) (late J) (𝓝 (X : ℂ)) := by
    rw [← hXe]
    refine ((mob_deriv q y t hxd).continuousAt.tendsto.comp hpos).congr' ?_
    filter_upwards [hlateJ] with s hs using (o5 s hs).symm
  have hbp : ∀ s ∈ Alive (around hWin z) g, b.pos s = posAt (around hWin z) g s + z := fun s hs => hγ.pos_eq hs
  -- the change of time reaches the end
  have hcof : ∀ T ∈ Alive (around hWin z) g, ∃ s ∈ J, T < ω s := by
    intro T hT
    by_contra hcon
    push Not at hcon
    obtain ⟨τ, hτT, him, hωτ⟩ := N27_1Q13.exists_end hvA.op hvA.low hn o1 o2 o3 hcon
    have hτ : τ ∈ Alive (around hWin z) g := low_alive hT hτT
    have h1 : Tendsto (fun s => posAt (around hWin z) g (ω s) + z) (late J) (𝓝 (posAt (around hWin z) g τ + z)) :=
      ((hγ.walks.continuousAt_pos hτ).tendsto.comp (hωτ.mono_right nhdsWithin_le_nhds)).add_const z
    have h2 := tendsto_nhds_unique (hblim.congr' (by
      filter_upwards [hlateJ] with s hs using hbp _ (o4 s hs))) h1
    have h3 : 0 < (posAt (around hWin z) g τ + z).im := N25_6Fin.mem_around_hWin.1 (hγ.walks.pos_mem hτ)
    rw [← h2, Complex.ofReal_im] at h3
    exact lt_irrefl _ h3
  -- late times of the ray are images of late times of the model ray
  have hJo : J.OrdConnected := N25_6Fin.ordConnected_alive
  have push : ∀ P : ℝ → Prop, (∀ᶠ s in late J, P (ω s)) → ∀ᶠ u in late (Alive (around hWin z) g), P u := by
    intro P hP
    obtain ⟨a, ha, h1⟩ := (N43_2Fin.mem_late hn).1 hP
    refine (N43_2Fin.mem_late hn').2 ⟨ω a, o4 a ha, fun u hu => ?_⟩
    obtain ⟨c, hc, hsc⟩ := hcof u hu.1
    have hac : a < c := (o1.lt_iff_lt ha hc).1 (hu.2.trans hsc)
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hac.le (o2.mono (hJo.out ha hc)) ⟨le_of_lt hu.2, hsc.le⟩
    have hsJ : s ∈ J := hJo.out ha hc hs
    exact h1 ⟨hsJ, (o1.lt_iff_lt ha hsJ).1 hu.2⟩
  have pushT : ∀ (f : ℝ → ℝ) (l : ℝ), Tendsto (fun s => f (ω s)) (late J) (𝓝 l) → Tendsto f (late (Alive (around hWin z) g)) (𝓝 l) :=
    fun f l h O hO => push (fun u => f u ∈ O) (h hO)
  have hbl : Tendsto b.pos (late (Alive (around hWin z) g)) (𝓝 (X : ℂ)) := fun O hO => push (fun u => b.pos u ∈ O) (hblim hO)
  refine ⟨hbl, push _ ?_⟩
  -- the secants
  set U : Set ℂ := (fun u : ℂ => u + Complex.I) ⁻¹' points A with hU
  have hUo : IsOpen U := A.isOpen.preimage (by fun_prop)
  have hUs : IsSimplyConnected U := by
    have e : U = (Homeomorph.addRight Complex.I) ⁻¹' points A := rfl
    have h1 : SimplyConnectedSpace (points A) := hAs
    have h2 : (Homeomorph.addRight Complex.I) '' U = points A := by rw [e]; exact image_preimage_eq _ (Homeomorph.surjective _)
    exact (((Homeomorph.addRight Complex.I).image U).trans (Homeomorph.setCongr h2)).toHomotopyEquiv.simplyConnectedSpace
  have h0U : (0 : ℂ) ∈ U := by show (0 : ℂ) + Complex.I ∈ points A; rwa [zero_add]
  have hUH : ∀ u ∈ U, u + Complex.I ∈ H := fun u hu => hA hu
  have hvU : ∀ s ∈ J, Complex.exp (v s) ∈ U := fun s hs => by
    show Complex.exp (v s) + Complex.I ∈ points A; rw [← hme]; exact hstay s hs
  have hΦd : DifferentiableOn ℂ (mobI q y t) U :=
    ((mob_diff q y t).comp (by fun_prop : DifferentiableOn ℂ (fun u : ℂ => u + Complex.I) U) hUH).sub_const _
  have hΦi : InjOn (mobI q y t) U := fun u hu u' hu' h =>
    add_right_cancel (mob_inj hy (hUH u hu) (hUH u' hu') (sub_left_injective h))
  have hge : ∀ u ∈ U, u * Complex.exp (G (u + Complex.I)) = mobI q y t u := fun u hu => by
    have h1 := G2 _ hu
    rw [add_sub_cancel_right] at h1
    rw [h1, hz]; rfl
  have hgd : DifferentiableOn ℂ (fun u => G (u + Complex.I)) U :=
    log_diff hUo hUs h0U hΦd hΦi (G1.comp (by fun_prop) fun u hu => hu) hge
  have hAc : ContinuousOn (Function.uncurry fun u u' => turnA t n (u + Complex.I) (u' + Complex.I)) (U ×ˢ U) :=
    ContinuousOn.comp (g := Function.uncurry (turnA t n)) (f := fun p : ℂ × ℂ => (p.1 + Complex.I, p.2 + Complex.I)) (turnA_cont t n)
      (by fun_prop) fun p hp => ⟨hUH _ hp.1, hUH _ hp.2⟩
  obtain ⟨hv', key⟩ := N27_1Q5.arg_image hvA hUo hUs h0U hΦd hΦi hvU hAc (fun u hu u' hu' => dd_arg q hy t n (hUH u hu) (hUH u' hu')) hgd hge
    (by show (G (0 + Complex.I)).im = turnA t n (0 + Complex.I) (0 + Complex.I)
        rw [zero_add]; exact G3)
  have hdeck : ∀ u : ℂ, deck 0 u = u := N27_1Q13.deck_zero
  have hwv : ∀ s ∈ J, w (ω s) = v s + G (Complex.exp (v s) + Complex.I) := fun s hs => by
    show deck 0 (Ray.logPath (around hWin z) g (ω s)) = deck 0 (Ray.logPath V₀ g' s) + G (Complex.exp (v s) + Complex.I)
    rw [hdeck, hdeck, G4 s hs, hme]
  -- late times of both rays turn by less than `π`
  have hx0 : (x : ℂ) - Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this
  have hX0 : (X : ℂ) - z ≠ 0 := fun h => by
    have := congrArg Complex.im h; rw [hz] at this; simp at this; exact hy.ne' this
  have e1 : ∀ᶠ s in late J, 0 < (Complex.exp (v s) / ((x : ℂ) - Complex.I)).re := by
    have h1 : Tendsto (fun s => (Complex.exp (v s) / ((x : ℂ) - Complex.I)).re) (late J) (𝓝 (((x : ℂ) - Complex.I) / ((x : ℂ) - Complex.I)).re) := by
      refine (Complex.continuous_re.tendsto _).comp (Tendsto.div_const ?_ _)
      simp only [hexp]; exact hpos.sub_const Complex.I
    rw [div_self hx0, Complex.one_re] at h1
    exact h1.eventually_const_lt one_pos
  have hwe : ∀ s, Complex.exp (w s) = b.pos s - z := fun s => by
    show _ = Complex.exp (w s) + z - z; ring
  have e2 : ∀ᶠ s in late J, 0 < (Complex.exp (w (ω s)) / ((X : ℂ) - z)).re := by
    have h1 : Tendsto (fun s => (Complex.exp (w (ω s)) / ((X : ℂ) - z)).re) (late J) (𝓝 (((X : ℂ) - z) / ((X : ℂ) - z)).re) := by
      refine (Complex.continuous_re.tendsto _).comp (Tendsto.div_const ?_ _)
      simp only [hwe]; exact hblim.sub_const z
    rw [div_self hX0, Complex.one_re] at h1
    exact h1.eventually_const_lt one_pos
  obtain ⟨u₀, hu₀, hu'⟩ := (late_basis hn).mem_iff.1 (e1.and e2)
  set S : Set ℝ := J ∩ Ioi u₀ with hS
  have hSc : IsPreconnected S := (hvA.ordConnected.inter ordConnected_Ioi).isPreconnected
  have im1 : ∀ s ∈ S, ∀ r ∈ S, |(v r - v s).im| < π := fun s hs r hr =>
    im_close hSc (hvA.cont.mono inter_subset_left) hx0 (fun u hu => (hu' hu).1) hs hr
  have im2 : ∀ s ∈ S, ∀ r ∈ S, |(w (ω r) - w (ω s)).im| < π := fun s hs r hr =>
    im_close (v := fun r => w (ω r)) hSc (hwA.cont.comp (o2.mono inter_subset_left) fun u hu => o4 u hu.1) hX0 (fun u hu => (hu' hu).2) hs hr
  have hrel : ∀ s ∈ S, ∀ r ∈ J, s < r → b.arg (ω s) (ω r) = m.arg s r + turnA t n (m.pos s) (m.pos r) := fun s hs r hr hsr => by
    have hr' : r ∈ S := ⟨hr, lt_trans hs.2 hsr⟩
    have h1 := key (v '' S) (hSc.image v (hvA.cont.mono inter_subset_left))
      (by rintro _ ⟨u, hu, rfl⟩; exact hvU u hu.1)
      (by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu2, rfl⟩
        refine ⟨im1 u hu u' hu2, ?_⟩
        rw [← hwv u hu.1, ← hwv u' hu2.1]
        exact im2 u hu u' hu2) s hs.1 r hr hsr ⟨s, hs, rfl⟩ ⟨r, hr', rfl⟩
    show logSecants (Alive (around hWin z) g) w (ω s) (ω r) + expTurn (w (ω s)) (w (ω r)) =
      (logSecants J v s r + expTurn (v s) (v r)) + _
    rw [secants_clock hwA hv' o1 o2 o3 o4 hwv hs.1 hr hsr, hwv s hs.1, hwv r hr, hme, hme]
    exact h1
  filter_upwards [hterm, late_mem hu₀] with s h2 hs
  have hs : s ∈ S := hs
  refine ⟨by rw [o5 s hs.1]; exact mob_im hy h2.1, pushT _ _ ?_⟩
  have h3 : Tendsto (fun r => turnA t n (m.pos s) (m.pos r)) (late J) (𝓝 (turnA t n (m.pos s) x)) := by
    have h4 : ContinuousAt (fun p => turnA t n (m.pos s) p) (x : ℂ) := by
      unfold turnA
      refine (continuousAt_const.add (ContinuousAt.neg ?_)).add continuousAt_const
      refine (Complex.continuousAt_arg ?_).comp (den_cont t).continuousAt
      left; rw [den_re, Complex.ofReal_re]; exact hx
    exact h4.tendsto.comp hpos
  have h5 := h2.2.add h3
  have h6 : ((x : ℂ) - m.pos s).arg + j * fullTurn + turnA t n (m.pos s) x =
      ((X : ℂ) - b.pos (ω s)).arg + ((j + n : ℤ) : ℝ) * fullTurn := by
    have := mob_arg q hy hx n h2.1
    rw [o5 s hs.1, ← hXe]
    unfold fullTurn
    push_cast
    linarith
  rw [h6] at h5
  refine h5.congr' ?_
  filter_upwards [late_mem hs.1] with r hr using (hrel s hs r hr.1 hr.2).symm

end IGBlueprint.Lib.N62_2Fin
