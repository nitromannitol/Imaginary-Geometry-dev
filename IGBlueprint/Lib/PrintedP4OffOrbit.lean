import IGBlueprint.Lib.PrintedP5Cut
import IGBlueprint.Lib.N29_13FinLin
import IGBlueprint.Lib.N29_1Z
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-!
Theorem 1.9 of Imaginary Geometry IV: a line has no common arc with its own past. The periodic orbit: a curve which
runs along itself repeats a compact piece for ever; the frontier of the unbounded complementary component of that piece
is then a simple loop which the curve runs through twice.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin IGBlueprint.Lib.N30_1Fin IGBlueprint.PrintedP5
open IGBlueprint.Lib.N28_2FinPer (outer)

namespace IGBlueprint.PrintedIV

/-- The complement of a simple arc is connected. -/
theorem isPreconnected_compl_arc {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) :
    IsPreconnected (γ '' Icc 0 1)ᶜ := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have haA : a ∉ γ '' Icc 0 1 := ha
  have hbA : b ∉ γ '' Icc 0 1 := hb
  have hlog := QuantumZipper.CA.Topo.hasLogOn_of_arc hγ hi (g := fun z => (z - a) / (z - b))
    ((continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
      fun z hz => sub_ne_zero.2 fun h : z = b => hbA (h ▸ hz))
    (fun z hz => div_ne_zero (sub_ne_zero.2 fun h => haA (h ▸ hz))
      (sub_ne_zero.2 fun h => hbA (h ▸ hz)))
  have h₁ := QuantumZipper.CA.Topo.not_separates_of_hasLogOn (isCompact_Icc.image_of_continuousOn hγ) haA hbA hlog
  exact ⟨_, connectedComponentIn_subset _ _, mem_connectedComponentIn ha, h₁, isPreconnected_connectedComponentIn⟩

theorem isPreconnected_compl_arc' {γ : ℝ → ℂ} {c d : ℝ} (hcd : c < d) (hγ : ContinuousOn γ (Icc c d))
    (hi : InjOn γ (Icc c d)) : IsPreconnected (γ '' Icc c d)ᶜ := by
  set e : ℝ → ℝ := fun t => c + (d - c) * t with he
  have hmap : MapsTo e (Icc 0 1) (Icc c d) := fun t ht => by
    constructor <;> simp only [he] <;> nlinarith [ht.1, ht.2]
  have himg : (γ ∘ e) '' Icc 0 1 = γ '' Icc c d := by
    rw [image_comp]
    congr 1
    refine Subset.antisymm hmap.image_subset fun u hu => ?_
    have hdc : 0 < d - c := sub_pos.2 hcd
    refine ⟨(u - c) / (d - c), ⟨div_nonneg (sub_nonneg.2 hu.1) hdc.le, (div_le_one hdc).2 (by linarith [hu.2])⟩, ?_⟩
    simp only [he]; field_simp; ring
  rw [← himg]
  refine isPreconnected_compl_arc (hγ.comp (by fun_prop) hmap) (hi.comp ?_ hmap)
  intro x _ y _ h
  simp only [he, add_right_inj] at h
  exact mul_left_cancel₀ (sub_pos.2 hcd).ne' h

/-- A point near the unbounded component, away from the set, is in it. -/
theorem mem_outer_of_near {C K : Set ℂ} (hC : IsClosed C) (hCK : C ⊆ K) {x : ℂ} (hx : x ∉ C)
    (hcl : x ∈ closure (outer K)) : x ∈ outer C := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen_compl x hx
  obtain ⟨w, ⟨U, hU, hUc, hwU, hUb⟩, hw⟩ := Metric.mem_closure_iff.1 hcl δ hδ
  rw [dist_comm] at hw
  refine ⟨ball x δ ∪ U, union_subset hb (hU.trans (compl_subset_compl.2 hCK)), ?_, Or.inl (mem_ball_self hδ),
    fun h => hUb (h.subset subset_union_right)⟩
  exact (convex_ball x δ).isPreconnected.union w (mem_ball.2 hw) hwU hUc

theorem isOpen_outer_of_isClosed {K : Set ℂ} (hK : IsClosed K) : IsOpen (outer K) := by
  refine Metric.isOpen_iff.2 fun x hx => ?_
  have hxK : x ∉ K := by
    obtain ⟨U, hU, -, hxU, -⟩ := hx
    exact hU hxU
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hK.isOpen_compl x hxK
  refine ⟨δ, hδ, fun w hw => ?_⟩
  obtain ⟨U, hU, hUc, hxU, hUb⟩ := hx
  exact ⟨ball x δ ∪ U, union_subset hb hU, (convex_ball x δ).isPreconnected.union x (mem_ball_self hδ) hxU hUc,
    Or.inl hw, fun h => hUb (h.subset subset_union_right)⟩

theorem outer_nonempty_of_isCompact {K : Set ℂ} (hK : IsCompact K) : (outer K).Nonempty := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℂ => z) continuousOn_id
  have hsub : {z : ℂ | M < z.re} ⊆ Kᶜ := fun z hz h =>
    absurd ((Complex.re_le_norm z).trans (hM z h)) (not_le.2 hz)
  have hne : ((M + 1 : ℝ) : ℂ) ∈ {z : ℂ | M < z.re} := by simp
  refine ⟨_, _, hsub, (convex_halfSpace_re_gt M).isPreconnected, hne, fun h => ?_⟩
  obtain ⟨B, hB⟩ := h.exists_norm_le
  have h1 := hB ((max M B + 1 : ℝ) : ℂ)
    (show M < ((max M B + 1 : ℝ) : ℂ).re by rw [Complex.ofReal_re]; linarith [le_max_left M B])
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  linarith [le_abs_self (max M B + 1), le_max_right M B]

/-- Followers up to every time are one follower. -/
theorem follower {y : ℝ → ℂ} {s r : ℝ} (harc : ∀ t, LocArc y t)
    (hfol : ∀ U, s ≤ U → ∃ σ, σ s = r ∧ Fol y y s U σ) :
    ∃ R : ℝ → ℝ, R s = r ∧ ∀ q, s ≤ q → Fol y y s q R := by
  choose! G hG₀ hG using hfol
  set R : ℝ → ℝ := fun q => G q q with hRdef
  have hR : ∀ q, s ≤ q → EqOn R (G q) (Icc s q) := fun q hq p hp =>
    Fol.eqOn harc (hG p hp.1) ((hG q hq).mono' le_rfl hp.2)
      ((hG₀ p hp.1).trans (hG₀ q hq).symm) hp.1 ⟨hp.1, le_rfl⟩
  exact ⟨R, hG₀ s le_rfl, fun q hq => ⟨(hG q hq).cont.congr (hR q hq), (hG q hq).mono.congr (hR q hq).symm,
    fun a ha => by rw [hR q hq ha]; exact (hG q hq).pos a ha⟩⟩

/-- A common arc of the line with itself, from the time `s` at the time `r`, goes on up to any time. -/
theorem follow_of_co {k : ℝ} {u₀ : ℂ} {z : ℝ → ℂ} {s r : ℝ} (h : Rul k u₀ z)
    (hco : Co (ex z) (ex z) s r) : ∀ U, s ≤ U → ∃ σ, σ s = r ∧ Fol (ex z) (ex z) s U σ := by
  classical
  have hX := h.cont_ex
  have key : ∀ U, s ≤ U → ∃ σ, σ s = r ∧ Fol (ex z) (ex z) s U σ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨B, hsB, hB⟩ := hcon
    obtain ⟨v₀, hv₀, σ₀, hσ₀, hf₀⟩ := hco
    let S := {u | s < u ∧ ∃ σ, σ s = r ∧ Fol (ex z) (ex z) s u σ}
    have hSB : ∀ u ∈ S, u ≤ B := by
      rintro u ⟨hsu, σ, h0, hf⟩
      by_contra hlt
      exact hB σ h0 (hf.mono' le_rfl (not_le.1 hlt).le)
    have hS0 : v₀ ∈ S := ⟨hv₀, σ₀, hσ₀, hf₀⟩
    set U := sSup S
    have hUs : s < U := lt_of_lt_of_le hv₀ (le_csSup ⟨B, hSB⟩ hS0)
    have hsig : ∀ q : ℝ, ∃ σ : ℝ → ℝ, q ∈ Ico s U → σ s = r ∧ Fol (ex z) (ex z) s q σ := fun q => by
      by_cases hq : q ∈ Ico s U
      · obtain ⟨u, ⟨-, σ, h0, hf⟩, hqu⟩ := exists_lt_of_lt_csSup ⟨_, hS0⟩ hq.2
        exact ⟨σ, fun _ => ⟨h0, hf.mono' le_rfl hqu.le⟩⟩
      · exact ⟨id, fun h => absurd h hq⟩
    choose G hG using hsig
    let R : ℝ → ℝ := fun q => G q q
    have hR : ∀ q ∈ Ico s U, EqOn R (G q) (Icc s q) := fun q hq p hp => by
      have hp' : p ∈ Ico s U := ⟨hp.1, hp.2.trans_lt hq.2⟩
      exact Fol.eqOn h.arc (hG p hp').2 ((hG q hq).2.mono' le_rfl hp.2)
        ((hG p hp').1.trans (hG q hq).1.symm) hp.1 ⟨hp.1, le_rfl⟩
    have hRF : ∀ q ∈ Ico s U, Fol (ex z) (ex z) s q R := fun q hq =>
      ⟨(hG q hq).2.cont.congr (hR q hq), (hG q hq).2.mono.congr (hR q hq).symm, fun a ha => by
        rw [hR q hq ha]; exact (hG q hq).2.pos a ha⟩
    obtain ⟨T, hT⟩ := limit_match hX hUs hRF
      (bdd_match hX (h.nolim _ (Complex.exp_ne_zero _)) hUs hRF)
    set ρ := Function.update R U T with hρ
    have hρs : ρ s = r := by
      rw [hρ, Function.update_of_ne hUs.ne]
      exact (hG s ⟨le_rfl, hUs⟩).1
    obtain ⟨u₁, hu₁, τ, hτ, hfτ⟩ := h.keep (s := U) (r := ρ U) (hT.pos U ⟨hUs.le, le_rfl⟩).symm
      ⟨-s, by simpa using hUs, _, by simp, fol_neg hT⟩
    have hg := Fol.glue hT hfτ hUs.le (le_of_lt hu₁) hτ.symm
    have : u₁ ∈ S := ⟨hUs.trans hu₁, _, by rw [ite_eq_left hUs.le]; exact hρs, hg⟩
    exact absurd (le_csSup ⟨B, hSB⟩ this) (not_le.2 hu₁)
  exact key

/-- **A common arc goes on for ever with a fixed number of additional turns.** -/
theorem lap_of_co {k : ℝ} {u₀ : ℂ} {z : ℝ → ℂ} {s r : ℝ} (h : Rul k u₀ z) (hsr : s < r)
    (hco : Co (ex z) (ex z) s r) : ∃ (i : ℤ) (R : ℝ → ℝ), R s = r ∧ ContinuousOn R (Ici s) ∧
      StrictMonoOn R (Ici s) ∧ (∀ t ∈ Ici s, t < R t) ∧ (∀ t ∈ Ici s, z (R t) = deck i (z t)) ∧
      ∀ U, s ≤ U → Fol (ex z) (ex z) s U R := by
  obtain ⟨R, hRs, hRF⟩ := follower h.arc (follow_of_co h hco)
  have hc : ContinuousOn R (Ici s) := fun t ht => by
    refine ((hRF (t + 1) (le_trans ht (by linarith))).cont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
    rw [← Ici_inter_Iic]
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))
  have hex : ∀ t ∈ Ici s, Complex.exp (z (R t)) = Complex.exp (z t) := fun t ht => (hRF t ht).pos t ⟨ht, le_rfl⟩
  obtain ⟨i, hi⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hex s self_mem_Ici)
  set g : Ici s → ℂ := fun t => z (R t) - z t with hg
  have hgc : Continuous g :=
    (h.cont.comp_continuousOn hc).domRestrict.sub (h.cont.comp continuous_subtype_val)
  have hgl : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).2 fun t => ?_
    filter_upwards [hgc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (g t) one_pos)] with v hv
    refine N29_1.exp_injOn_ball (g t) hv (mem_ball_self one_pos) ?_
    simp only [hg, Complex.exp_sub, hex _ v.2, hex _ t.2, div_self (Complex.exp_ne_zero _)]
  have : PreconnectedSpace (Ici s) := Subtype.preconnectedSpace isPreconnected_Ici
  have hdeck : ∀ t ∈ Ici s, z (R t) = deck i (z t) := fun t ht => by
    have h1 : g ⟨t, ht⟩ = g ⟨s, self_mem_Ici⟩ := hgl.apply_eq_of_preconnectedSpace _ _
    simp only [hg] at h1
    rw [hi, add_sub_cancel_left] at h1
    rw [sub_eq_iff_eq_add'] at h1
    rw [h1]
    simp only [deck, fullTurn]; push_cast; ring
  exact ⟨i, R, hRs, hc, fun p hp q hq hpq => (hRF q hq).mono ⟨hp, hpq.le⟩ ⟨hq, le_rfl⟩ hpq,
    fun t ht => lt_match h.arc (hRF t ht) (hRs ▸ hsr) t ⟨ht, le_rfl⟩, hdeck, hRF⟩

/-- **No periodic curve.** A locally injective curve whose simple loops are never approached from outside, and are
never followed again, forwards or backwards, has no common arc with itself. -/
theorem false_of_follow {y : ℝ → ℂ} (hy : Continuous y) (harc : ∀ t, LocArc y t)
    (hloop : ∀ a b, a < b → y a = y b → InjOn y (Ico a b) → ¬ ∃ᶠ t in 𝓝[<] a, y t ∈ outer (y '' Icc a b))
    (hco : ∀ a b, a < b → y a = y b → InjOn y (Ico a b) → ¬ Co y y a b)
    (hrev : ∀ a b, ¬ Co y (neg y) a (-b))
    {s r : ℝ} (hsr : s < r) (hfol : ∀ U, s ≤ U → ∃ σ, σ s = r ∧ Fol y y s U σ) : False := by
  obtain ⟨R, hRs, hRF⟩ := follower harc hfol
  have hmono : StrictMonoOn R (Ici s) := fun p hp q hq hpq => (hRF q hq).mono ⟨hp, hpq.le⟩ ⟨hq, le_rfl⟩ hpq
  have hpos : ∀ q, s ≤ q → y (R q) = y q := fun q hq => (hRF q hq).pos q ⟨hq, le_rfl⟩
  have hlt : ∀ q, s ≤ q → q < R q := fun q hq => lt_match harc (hRF q hq) (hRs ▸ hsr) q ⟨hq, le_rfl⟩
  have hsr' : s ≤ r := hsr.le
  -- every value is taken again and again
  have hvisit : ∀ q, s ≤ q → ∀ T, ∃ q', T ≤ q' ∧ y q' = y q := by
    intro q hq T
    by_contra hcon
    push Not at hcon
    have hit : ∀ n, s ≤ R^[n] q ∧ y (R^[n] q) = y q := by
      intro n
      induction n with
      | zero => exact ⟨hq, rfl⟩
      | succ n ih =>
        rw [iterate_succ_apply']
        exact ⟨ih.1.trans (hlt _ ih.1).le, (hpos _ ih.1).trans ih.2⟩
    have hinc : Monotone fun n => R^[n] q := monotone_nat_of_le_succ fun n => by
      rw [iterate_succ_apply']; exact (hlt _ (hit n).1).le
    have hbd : ∀ n, R^[n] q < T := fun n => by
      by_contra h
      exact hcon _ (not_lt.1 h) (hit n).2
    have hb : BddAbove (range fun n => R^[n] q) := ⟨T, by rintro _ ⟨n, rfl⟩; exact (hbd n).le⟩
    set L := ⨆ n, R^[n] q with hL
    have hlim : Tendsto (fun n => R^[n] q) atTop (𝓝 L) := tendsto_atTop_ciSup hinc hb
    have hsL : s ≤ L := (hit 0).1.trans (le_ciSup hb 0)
    have hLT : L ≤ T := ciSup_le fun n => (hbd n).le
    have hsT : s ≤ T := hsL.trans hLT
    have h1 : Tendsto (fun n => R (R^[n] q)) atTop (𝓝 (R L)) := by
      refine Tendsto.comp (((hRF T hsT).cont L ⟨hsL, hLT⟩).tendsto) (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
      exact Eventually.of_forall fun n => ⟨(hit n).1, (hbd n).le⟩
    have h2 : Tendsto (fun n => R (R^[n] q)) atTop (𝓝 L) := by
      refine (hlim.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      exact iterate_succ_apply' R n q
    exact (hlt L hsL).ne' (tendsto_nhds_unique h1 h2)
  -- the compact piece which carries everything
  set K := y '' Icc s r with hKdef
  have hKc : IsCompact K := isCompact_Icc.image hy
  have hin : ∀ q, s ≤ q → y q ∈ K := by
    intro q hq
    set E := Icc s q ∩ y ⁻¹' {y q} with hE
    have hEc : IsCompact E := isCompact_Icc.inter_right (isClosed_singleton.preimage hy)
    have hm : sInf E ∈ E := hEc.sInf_mem ⟨q, ⟨hq, le_rfl⟩, rfl⟩
    have hm1 : s ≤ sInf E := hm.1.1
    have hmr : sInf E ≤ r := by
      by_contra hcon
      push Not at hcon
      obtain ⟨u, hu, hRu⟩ := intermediate_value_Icc hm1 (hRF _ hm1).cont
        ⟨by rw [hRs]; exact hcon.le, (hlt _ hm1).le⟩
      have huE : u ∈ E := ⟨⟨hu.1, hu.2.trans hm.1.2⟩, by
        show y u = y q
        rw [← hpos u hu.1, hRu]; exact hm.2⟩
      have h1 := csInf_le hEc.bddBelow huE
      have h2 := hlt u hu.1
      linarith
    exact ⟨_, ⟨hm1, hmr⟩, hm.2⟩
  set O := outer K with hOdef
  have hOo : IsOpen O := isOpen_outer_of_isClosed hKc.isClosed
  have hOK : ∀ x ∈ O, x ∉ K := fun x ⟨U, hU, _, hxU, _⟩ => hU hxU
  set B := frontier O with hBdef
  have hBK : B ⊆ K := by
    intro x hx
    by_contra hxK
    have hx' : x ∉ O := fun h => hx.2 (hOo.interior_eq.symm ▸ h)
    exact hx' (mem_outer_of_near hKc.isClosed Subset.rfl hxK hx.1)
  have hBne : B.Nonempty := by
    rw [hBdef, nonempty_iff_ne_empty, Ne, frontier_eq_empty_iff]
    rintro (h | h)
    · exact (outer_nonempty_of_isCompact hKc).ne_empty h
    · exact hOK _ (h ▸ mem_univ _ : y s ∈ O) ⟨s, ⟨le_rfl, hsr'⟩, rfl⟩
  -- the first loop from a time on the frontier starts at that time
  have hfirst : ∀ τ, s ≤ τ → y τ ∈ B → ∃ b, τ < b ∧ y b = y τ ∧ InjOn y (Ico τ b) := by
    intro τ hτ hτB
    have hn : ¬ InjOn y (Ici τ) := fun h =>
      (hlt τ hτ).ne (h self_mem_Ici (hlt τ hτ).le (hpos τ hτ).symm)
    obtain ⟨a, b, ha, hab, hyab, hi⟩ := first_loop hy (fun t => by
      obtain ⟨d, hd, -, hinj⟩ := harc t
      refine ⟨d, hd, hinj.mono fun x hx => ?_⟩
      rw [mem_ball, Real.dist_eq, abs_lt] at hx
      exact ⟨by linarith, by linarith⟩) hn
    rcases ha.eq_or_lt with h | h
    · exact ⟨b, h ▸ hab, h ▸ hyab.symm, hi⟩
    exfalso
    have hloopi : InjOn y (Ico a b) := hi.mono (Ico_subset_Ico ha le_rfl)
    set C := y '' Icc a b with hC
    have hCc : IsClosed C := (isCompact_Icc.image hy).isClosed
    have hCK : C ⊆ K := by
      rintro _ ⟨t, ht, rfl⟩
      exact hin t (hτ.trans (ha.trans ht.1))
    have hdis : MapsTo y (Ico τ a) Cᶜ := by
      rintro t ht ⟨u, hu, he⟩
      have htb : t ∈ Ico τ b := ⟨ht.1, ht.2.trans hab⟩
      rcases hu.2.eq_or_lt with h' | h'
      · have : y a = y t := by rw [hyab, ← h']; exact he
        exact ht.2.ne (hi htb ⟨ha, hab⟩ this.symm)
      · have := hi ⟨ha.trans hu.1, h'⟩ htb he
        exact absurd (this ▸ hu.1) (not_le.2 ht.2)
    have hτC : y τ ∈ outer C :=
      mem_outer_of_near hCc hCK (hdis ⟨le_rfl, h⟩) (frontier_subset_closure hτB)
    have hall : ∀ t ∈ Ico τ a, y t ∈ outer C := by
      intro t ht
      obtain ⟨U, hU, hUc, hτU, hUb⟩ := hτC
      refine ⟨U ∪ y '' Ico τ a, union_subset hU hdis.image_subset, ?_, Or.inr ⟨t, ht, rfl⟩,
        fun hb => hUb (hb.subset subset_union_left)⟩
      exact hUc.union (y τ) hτU ⟨τ, ⟨le_rfl, h⟩, rfl⟩ (isPreconnected_Ico.image y hy.continuousOn)
    refine hloop a b hab hyab hloopi (Eventually.frequently ?_)
    filter_upwards [Ico_mem_nhdsLT h] with t ht using hall t ht
  -- every such loop contains the frontier
  have hsub : ∀ a b, R r ≤ a → a < b → y a = y b → InjOn y (Ico a b) → B ⊆ y '' Icc a b := by
    intro a b ha hab hyab hi p hp
    by_contra hpC
    obtain ⟨q₀, hq₀, hq₀p⟩ := hBK hp
    have hv : R q₀ ∈ Icc r (R r) := ⟨hRs ▸ hmono.monotoneOn self_mem_Ici hq₀.1 hq₀.1,
      hmono.monotoneOn hq₀.1 hsr' hq₀.2⟩
    set E := Icc r a ∩ y ⁻¹' {p} with hE
    have hEc : IsCompact E := isCompact_Icc.inter_right (isClosed_singleton.preimage hy)
    have hm : sSup E ∈ E := hEc.sSup_mem ⟨R q₀, ⟨hv.1, hv.2.trans ha⟩, (hpos q₀ hq₀.1).trans hq₀p⟩
    set m := sSup E with hmdef
    have hym : y m = p := hm.2
    have hma : m < a := hm.1.2.lt_of_ne fun h => hpC ⟨a, ⟨le_rfl, hab.le⟩, h ▸ hym⟩
    obtain ⟨b', hmb, hyb, hib⟩ := hfirst m (hsr'.trans hm.1.1) (hym.symm ▸ hp)
    rcases le_or_gt b' a with h | h
    · have h1 : b' ∈ E := ⟨⟨hm.1.1.trans hmb.le, h⟩, hyb.trans hym⟩
      exact absurd (le_csSup hEc.bddAbove h1) (not_le.2 hmb)
    rcases le_or_gt b' b with h' | h'
    · exact hpC ⟨b', ⟨h.le, h'⟩, hyb.trans hym⟩
    exact hab.ne (hib ⟨hma.le, h⟩ ⟨hma.le.trans hab.le, h'⟩ hyab)
  -- and is contained in it
  have hsup : ∀ a b, a < b → y a = y b → InjOn y (Ico a b) → y '' Icc a b ⊆ K → B ⊆ y '' Icc a b →
      y '' Icc a b ⊆ B := by
    intro a b hab hyab hi hCK hBC x hxC
    by_contra hxB
    set L := b - a with hLdef
    have hL : 0 < L := sub_pos.2 hab
    have : Fact (0 < L) := ⟨hL⟩
    have haL : a + L = b := by rw [hLdef]; ring
    set Y : ℝ → ℂ := fun t => y (toIcoMod hL a t) with hY
    have hYc : Continuous Y := by
      have h := AddCircle.liftIco_continuous (p := L) (a := a) (f := y) (by rw [haL]; exact hyab) hy.continuousOn
      exact h.comp (AddCircle.continuous_mk' L)
    have hm : ∀ t, toIcoMod hL a t ∈ Ico a b := fun t => haL ▸ toIcoMod_mem_Ico hL a t
    have hYy : ∀ u ∈ Icc a b, Y u = y u := fun u hu => by
      rcases hu.2.eq_or_lt with h | h
      · have : toIcoMod hL a b = a := by
          rw [← haL, toIcoMod_add_right, toIcoMod_apply_left]
        simp only [hY, h, this, hyab]
      · simp only [hY, (toIcoMod_eq_self hL).2 ⟨hu.1, haL.symm ▸ h⟩]
    have hYmod : ∀ c t, Y (toIcoMod hL c t) = Y t := fun c t => by
      have e : toIcoMod hL c t = t - toIcoDiv hL c t • L := (self_sub_toIcoDiv_zsmul hL c t).symm
      simp only [hY, e, toIcoMod_sub_zsmul]
    obtain ⟨c, hc, rfl⟩ := hxC
    have hYinj : InjOn Y (Ico c (c + L)) := by
      intro u hu v hv huv
      have h1 : toIcoMod hL a u = toIcoMod hL a v := hi (hm u) (hm v) huv
      have h2 : toIcoMod hL c u = toIcoMod hL c v := by
        obtain ⟨n, hn⟩ := (toIcoMod_inj hL (c := a)).1 h1 |> AddCommGroup.modEq_iff_eq_add_zsmul.1
        rw [hn, toIcoMod_add_zsmul]
      rwa [(toIcoMod_eq_self hL).2 hu, (toIcoMod_eq_self hL).2 hv] at h2
    have hYcx : Y c = y c := hYy c hc
    have hev : ∀ᶠ t in 𝓝 c, Y t ∉ B :=
      hYc.continuousAt.eventually_mem (isClosed_frontier.isOpen_compl.mem_nhds (hYcx ▸ hxB))
    obtain ⟨d, hd, hdB⟩ := Metric.eventually_nhds_iff.1 hev
    set δ := min (d / 2) (L / 4) with hδdef
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδd : δ < d := (min_le_left _ _).trans_lt (by linarith)
    have hδL : δ ≤ L / 4 := min_le_right _ _
    have hcd : c + δ < c + L - δ := by linarith
    have harcI : Icc (c + δ) (c + L - δ) ⊆ Ico c (c + L) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hA := isPreconnected_compl_arc' hcd hYc.continuousOn (hYinj.mono harcI)
    set A := Y '' Icc (c + δ) (c + L - δ) with hAdef
    have hAK : A ⊆ K := by
      rintro _ ⟨t, -, rfl⟩
      exact hCK ⟨_, Ico_subset_Icc_self (hm t), rfl⟩
    have hBA : B ⊆ A := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := hBC hw
      set t := toIcoMod hL (c - δ) u with ht
      have htm := toIcoMod_mem_Ico hL (c - δ) u
      rw [← ht] at htm
      have hYt : Y t = y u := (hYmod _ _).trans (hYy u hu)
      refine ⟨t, ⟨?_, by linarith [htm.2]⟩, hYt⟩
      by_contra h
      push Not at h
      refine hdB (y := t) ?_ (hYt ▸ hw)
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [htm.1], by linarith⟩
    have hcA : y c ∉ A := by
      rintro ⟨t, ht, he⟩
      have := hYinj (harcI ht) ⟨le_rfl, by linarith⟩ (he.trans hYcx.symm)
      linarith [ht.1]
    have hOA : O ⊆ Aᶜ := fun w hw h => hOK w hw (hAK h)
    have hAO : Aᶜ ⊆ O := by
      refine hA.subset_left_of_subset_union hOo isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) (fun w hw => ?_) ?_
      · by_cases h : w ∈ closure O
        · exact Or.inl (by
            by_contra hwO
            exact hw (hBA ⟨h, fun hi' => hwO (interior_subset hi')⟩))
        · exact Or.inr h
      · obtain ⟨w, hw⟩ := outer_nonempty_of_isCompact hKc
        exact ⟨w, hOA hw, hw⟩
    exact hOK _ (hAO hcA) (hCK ⟨c, hc, rfl⟩)
  -- two consecutive loops
  obtain ⟨p, hp⟩ := hBne
  obtain ⟨q₀, hq₀, hq₀p⟩ := hBK hp
  obtain ⟨b₀, hb₀, hyb₀⟩ := hvisit q₀ hq₀.1 (R r)
  have hrR : r ≤ R r := (hlt r hsr').le
  have hb₀s : s ≤ b₀ := hsr'.trans (hrR.trans hb₀)
  have hb₀B : y b₀ ∈ B := by rw [hyb₀, hq₀p]; exact hp
  obtain ⟨b₁, h01, hy01, hi0⟩ := hfirst b₀ hb₀s hb₀B
  have hb₁B : y b₁ ∈ B := hy01 ▸ hb₀B
  obtain ⟨b₂, h12, hy12, hi1⟩ := hfirst b₁ (hb₀s.trans h01.le) hb₁B
  have hCK : ∀ a b, s ≤ a → y '' Icc a b ⊆ K := fun a b ha => by
    rintro _ ⟨t, ht, rfl⟩
    exact hin t (ha.trans ht.1)
  have hS0 := hsub b₀ b₁ hb₀ h01 hy01.symm hi0
  have hS1 := hsub b₁ b₂ (hb₀.trans h01.le) h12 hy12.symm hi1
  have hC1 := hsup b₁ b₂ h12 hy12.symm hi1 (hCK _ _ (hb₀s.trans h01.le)) hS1
  -- the second loop read on the first
  have hex : ∀ t ∈ Ioo b₁ b₂, ∃ u ∈ Ioo b₀ b₁, y u = y t := by
    intro t ht
    obtain ⟨u, hu, hut⟩ := hS0 (hC1 ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
    have hne : y t ≠ y b₁ := fun h =>
      ht.1.ne' (hi1 ⟨ht.1.le, ht.2⟩ ⟨le_rfl, h12⟩ h)
    refine ⟨u, ⟨hu.1.lt_of_ne ?_, hu.2.lt_of_ne ?_⟩, hut⟩
    · rintro rfl
      exact hne (hut.symm.trans hy01.symm)
    · rintro rfl
      exact hne hut.symm
  choose! φ hφI hφy using hex
  have huniq : ∀ t ∈ Ioo b₁ b₂, ∀ u ∈ Icc b₀ b₁, y u = y t → u = φ t := by
    intro t ht u hu hut
    have hne : y t ≠ y b₁ := fun h => ht.1.ne' (hi1 ⟨ht.1.le, ht.2⟩ ⟨le_rfl, h12⟩ h)
    have hu1 : u < b₁ := hu.2.lt_of_ne fun h => hne (h ▸ hut.symm)
    exact hi0 ⟨hu.1, hu1⟩ (Ioo_subset_Ico_self (hφI t ht)) (hut.trans (hφy t ht).symm)
  have hφc : ContinuousOn φ (Ioo b₁ b₂) := by
    intro t ht
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
      (eventually_nhdsWithin_of_forall fun v hv => Ioo_subset_Icc_self (hφI v hv)) fun u hu hcl => ?_
    refine huniq t ht u hu ?_
    have h1 : MapClusterPt (y u) (𝓝[Ioo b₁ b₂] t) (y ∘ φ) := hcl.continuousAt_comp hy.continuousAt
    have h2 : Tendsto (y ∘ φ) (𝓝[Ioo b₁ b₂] t) (𝓝 (y t)) :=
      (hy.continuousAt.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun v hv => (hφy v hv).symm)
    exact eq_of_nhds_neBot (h1.clusterPt.mono h2)
  have hφi : InjOn φ (Ioo b₁ b₂) := by
    intro u hu v hv h
    have : y u = y v := by rw [← hφy u hu, ← hφy v hv, h]
    exact hi1 (Ioo_subset_Ico_self hu) (Ioo_subset_Ico_self hv) this
  set c := (b₁ + b₂) / 2 with hc
  have hc1 : b₁ < c := by rw [hc]; linarith
  have hc2 : c < b₂ := by rw [hc]; linarith
  have hIoc : Ioc b₁ c ⊆ Ioo b₁ b₂ := fun t ht => ⟨ht.1, ht.2.trans_lt hc2⟩
  -- the limit of `φ` at the start is one of the two ends
  have hend : ∀ l ∈ Icc b₀ b₁, Tendsto φ (𝓝[>] b₁) (𝓝 l) → l = b₀ ∨ l = b₁ := by
    intro l hl ht
    have h1 : Tendsto (y ∘ φ) (𝓝[>] b₁) (𝓝 (y l)) := (hy.tendsto l).comp ht
    have h2 : Tendsto (y ∘ φ) (𝓝[>] b₁) (𝓝 (y b₁)) := by
      refine (hy.continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h12] with v hv using (hφy v hv).symm
    have h3 : y l = y b₁ := tendsto_nhds_unique h1 h2
    rcases hl.2.eq_or_lt with h | h
    · exact Or.inr h
    · exact Or.inl (hi0 ⟨hl.1, h⟩ ⟨le_rfl, h01⟩ (h3.trans hy01))
  have hext : ∀ e, Tendsto φ (𝓝[>] b₁) (𝓝 e) → ContinuousOn (update φ b₁ e) (Icc b₁ c) := by
    intro e he t ht
    rcases ht.1.eq_or_lt with h | h
    · subst h
      rw [continuousWithinAt_update_same]
      refine he.mono_left (nhdsWithin_mono _ fun v hv => ?_)
      exact lt_of_le_of_ne hv.1.1 (Ne.symm hv.2)
    · have htI : t ∈ Ioo b₁ b₂ := hIoc ⟨h, ht.2⟩
      have h1 : ContinuousAt φ t := hφc.continuousAt (isOpen_Ioo.mem_nhds htI)
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds h] with v hv
      rw [update_of_ne (ne_of_gt hv)]
  have hmem : φ '' Ioo b₁ b₂ ⊆ Icc b₀ b₁ := by
    rintro _ ⟨v, hv, rfl⟩
    exact Ioo_subset_Icc_self (hφI v hv)
  have hne12 : (Ioo b₁ b₂).Nonempty := ⟨c, hc1, hc2⟩
  have hb : BddBelow (φ '' Ioo b₁ b₂) := bddBelow_Icc.mono hmem
  have ha : BddAbove (φ '' Ioo b₁ b₂) := bddAbove_Icc.mono hmem
  have hcI : c ∈ Ioo b₁ b₂ := ⟨hc1, hc2⟩
  have hposv : ∀ e, y e = y b₁ → ∀ v ∈ Icc b₁ c, y (update φ b₁ e v) = y v := by
    intro e he v hv
    rcases hv.1.eq_or_lt with h | h
    · subst h; rw [update_self, he]
    · rw [update_of_ne h.ne']; exact hφy v (hIoc ⟨h, hv.2⟩)
  rcases hφc.strictMonoOn_of_injOn_Ioo h12 hφi with hm | hm
  · have ht := hm.monotoneOn.tendsto_nhdsWithin_Ioo_right hne12 hb
    set l := sInf (φ '' Ioo b₁ b₂) with hl
    have hlI : l ∈ Icc b₀ b₁ :=
      ⟨le_csInf (hne12.image _) fun w hw => (hmem hw).1,
        (csInf_le hb ⟨c, hcI, rfl⟩).trans (hmem ⟨c, hcI, rfl⟩).2⟩
    have hl0 : l = b₀ := (hend l hlI ht).resolve_right fun h =>
      absurd ((csInf_le hb ⟨c, hcI, rfl⟩).trans_lt (hφI c hcI).2) (by rw [← hl, h]; exact lt_irrefl _)
    refine hco b₀ b₁ h01 hy01.symm hi0 (Co.symm ⟨c, hc1, update φ b₁ b₀, update_self .., hext _ (hl0 ▸ ht), ?_, ?_⟩)
    · intro u hu v hv huv
      rw [update_of_ne (hu.1.trans_lt huv).ne']
      rcases hu.1.eq_or_lt with h | h
      · subst h; rw [update_self]; exact (hφI v (hIoc ⟨huv, hv.2⟩)).1
      · rw [update_of_ne h.ne']
        exact hm (hIoc ⟨h, hu.2⟩) (hIoc ⟨h.trans huv, hv.2⟩) huv
    · exact hposv b₀ hy01.symm
  · have ht : Tendsto φ (𝓝[>] b₁) (𝓝 (sSup (φ '' Ioo b₁ b₂))) :=
      hm.antitoneOn.tendsto_nhdsWithin_Ioo_right hne12 ha
    set l := sSup (φ '' Ioo b₁ b₂) with hl
    have hlI : l ∈ Icc b₀ b₁ :=
      ⟨(hmem ⟨c, hcI, rfl⟩).1.trans (le_csSup ha ⟨c, hcI, rfl⟩),
        csSup_le (hne12.image _) fun w hw => (hmem hw).2⟩
    have hl1 : l = b₁ := (hend l hlI ht).resolve_left fun h =>
      absurd ((hφI c hcI).1.trans_le (le_csSup ha ⟨c, hcI, rfl⟩)) (by rw [← hl, h]; exact lt_irrefl _)
    refine hrev b₁ b₁ ⟨c, hc1, fun v => -update φ b₁ b₁ v, by simp, (hext _ (hl1 ▸ ht)).neg, ?_, ?_⟩
    · intro u hu v hv huv
      refine neg_lt_neg ?_
      rw [update_of_ne (hu.1.trans_lt huv).ne']
      rcases hu.1.eq_or_lt with h | h
      · subst h; rw [update_self]; exact (hφI v (hIoc ⟨huv, hv.2⟩)).2
      · rw [update_of_ne h.ne']
        exact hm (hIoc ⟨h, hu.2⟩) (hIoc ⟨h.trans huv, hv.2⟩) huv
    · intro v hv
      show y (- -update φ b₁ b₁ v) = y v
      rw [neg_neg]; exact hposv b₁ rfl v hv

end IGBlueprint.PrintedIV
