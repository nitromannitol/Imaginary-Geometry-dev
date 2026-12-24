import IGBlueprint.Lib.N11_4TglSph

/-! # Node 11.4, `LaneAgree`: two strands with the same pieces in a window

`match_log`: two arcs which have the same points in an open set `D`, in the same order. If a function without zeros is 1 off `D`, then its logarithms
along the two arcs have the same increase. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgl
open IGBlueprint IGBlueprint.Lib

local notation "I" => Icc (0 : ℝ) 1

/-- Along a connected set a function with `exp k = 1` is constant. -/
theorem int_const {T : Type*} [TopologicalSpace T] {G : Set T} (hG : IsPreconnected G) {k : T → ℂ} (hk : ContinuousOn k G) (h1 : ∀ x ∈ G, Complex.exp (k x) = 1)
    {x y : T} (hx : x ∈ G) (hy : y ∈ G) : k x = k y :=
  N51_3Fin.log_const (hG.image k hk) (F := id) continuousOn_id (by rintro _ ⟨x, hx, rfl⟩; exact h1 x hx) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

theorem near_right {S : Set ℝ} {t c : ℝ} (hS : S ∈ 𝓝[I] t) (h1 : t < c) (h0 : 0 ≤ t) (hc : c ≤ 1) : ∃ t' ∈ Ioo t c, t' ∈ S ∧ t' ∈ I := by
  have h2 : Ioo t c ∈ 𝓝[>] t := Ioo_mem_nhdsGT h1
  have h3 : S ∈ 𝓝[>] t := by
    have : 𝓝[Ioo t c] t ≤ 𝓝[I] t := nhdsWithin_mono _ fun x hx => ⟨h0.trans hx.1.le, hx.2.le.trans hc⟩
    rw [nhdsWithin_Ioo_eq_nhdsGT h1] at this
    exact this hS
  obtain ⟨x, hx, hx'⟩ := (nonempty_of_mem (f := 𝓝[>] t) (inter_mem h2 h3) : (Ioo t c ∩ S).Nonempty)
  exact ⟨x, hx, hx', h0.trans hx.1.le, hx.2.le.trans hc⟩

theorem near_left {S : Set ℝ} {t c : ℝ} (hS : S ∈ 𝓝[I] t) (h1 : c < t) (h0 : 0 ≤ c) (hc : t ≤ 1) : ∃ t' ∈ Ioo c t, t' ∈ S ∧ t' ∈ I := by
  have h2 : Ioo c t ∈ 𝓝[<] t := Ioo_mem_nhdsLT h1
  have h3 : S ∈ 𝓝[<] t := by
    have : 𝓝[Ioo c t] t ≤ 𝓝[I] t := nhdsWithin_mono _ fun x hx => ⟨h0.trans hx.1.le, hx.2.le.trans hc⟩
    rw [nhdsWithin_Ioo_eq_nhdsLT h1] at this
    exact this hS
  obtain ⟨x, hx, hx'⟩ := (nonempty_of_mem (f := 𝓝[<] t) (inter_mem h2 h3) : (Ioo c t ∩ S).Nonempty)
  exact ⟨x, hx, hx', h0.trans hx.1.le, hx.2.le.trans hc⟩

variable {m n : ℝ → Sph} {D : Set Sph}

/-- **The same increase along both arcs.** -/
theorem match_log (hm : ContinuousOn m I) (hn : ContinuousOn n I) (hmi : InjOn m I) (hni : InjOn n I) (hD : IsOpen D)
    (same : m '' I ∩ D = n '' I ∩ D)
    (order : ∀ u ∈ I, ∀ v ∈ I, ∀ u' ∈ I, ∀ v' ∈ I, m u ∈ D → m v ∈ D → m u = n u' → m v = n v' → u < v → u' < v')
    {h : Sph → ℂ} (h1 : ∀ s ∈ I, m s ∉ D → h (m s) = 1) (h2 : ∀ t ∈ I, n t ∉ D → h (n t) = 1) {U V : ℝ → ℂ} (hU : ContinuousOn U I) (hV : ContinuousOn V I)
    (eU : ∀ s ∈ I, Complex.exp (U s) = h (m s)) (eV : ∀ t ∈ I, Complex.exp (V t) = h (n t)) : U 0 - V 0 = U 1 - V 1 := by
  have order' : ∀ u ∈ I, ∀ v ∈ I, ∀ u' ∈ I, ∀ v' ∈ I, n u' ∈ D → n v' ∈ D → m u = n u' → m v = n v' → u' < v' → u < v := by
    intro u hu v hv u' hu' v' hv' du dv eu ev huv
    rcases lt_trichotomy u v with k | k | k
    · exact k
    · subst k; exact absurd (hni hu' hv' (eu.symm.trans ev)) huv.ne
    · exact absurd (order v hv u hu v' hv' u' hu' (ev ▸ dv) (eu ▸ du) ev eu k) huv.le.not_gt
  set G : Set (ℝ × ℝ) := {p | p ∈ I ×ˢ I ∧ ∀ s' ∈ I, ∀ t' ∈ I, m s' = n t' → n t' ∈ D → (t' < p.2 → s' ≤ p.1) ∧ (p.2 < t' → p.1 ≤ s')} with hGd
  have cG : IsClosed G := by
    have e : G = I ×ˢ I ∩ ⋂ (s' : ℝ) (t' : ℝ) (_ : s' ∈ I ∧ t' ∈ I ∧ m s' = n t' ∧ n t' ∈ D), ({p | p.2 ≤ t'} ∪ {p | s' ≤ p.1}) ∩ ({p | t' ≤ p.2} ∪ {p | p.1 ≤ s'}) := by
      ext p
      simp only [hGd, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union]
      refine and_congr_right fun _ => ⟨fun H s' t' k => ?_, fun H s' hs t' ht e d => ?_⟩
      · have := H s' k.1 t' k.2.1 k.2.2.1 k.2.2.2
        exact ⟨(le_or_gt p.2 t').imp_right this.1, (le_or_gt t' p.2).imp_right this.2⟩
      · have := H s' t' ⟨hs, ht, e, d⟩
        exact ⟨fun k => this.1.resolve_left k.not_ge, fun k => this.2.resolve_left k.not_ge⟩
    rw [e]
    refine (isClosed_Icc.prod isClosed_Icc).inter (isClosed_iInter fun s' => isClosed_iInter fun t' => isClosed_iInter fun _ => ?_)
    exact ((isClosed_le continuous_snd continuous_const).union (isClosed_le continuous_const continuous_fst)).inter
      ((isClosed_le continuous_const continuous_snd).union (isClosed_le continuous_fst continuous_const))
  have kG : IsCompact G := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset cG fun p hp => hp.1
  -- each fibre is a nonempty interval
  have fib : ∀ t ∈ I, ∃ s, (s, t) ∈ G := by
    intro t ht
    set A : Set ℝ := insert 0 {s' | s' ∈ I ∧ ∃ t' ∈ I, m s' = n t' ∧ n t' ∈ D ∧ t' < t} with hA
    have A1 : ∀ s ∈ A, s ≤ 1 := by rintro s (rfl | h); exacts [zero_le_one, h.1.2]
    have bA : BddAbove A := ⟨1, A1⟩
    refine ⟨sSup A, ⟨⟨le_csSup bA (mem_insert _ _), csSup_le ⟨0, mem_insert _ _⟩ A1⟩, ht⟩, fun s' hs t' ht' e d => ⟨fun k => ?_, fun k => ?_⟩⟩
    · exact le_csSup bA (Or.inr ⟨hs, t', ht', e, d, k⟩)
    · refine csSup_le ⟨0, mem_insert _ _⟩ ?_
      rintro s (rfl | ⟨h3, t'', h4, h5, h6, h7⟩)
      · exact hs.1
      · exact (order' s h3 s' hs t'' h4 t' ht' h6 d h5 e (h7.trans k)).le
  have pG : IsPreconnected G := by
    refine fiber_conn kG ?_ fun t => ?_
    · have : Prod.snd '' G = I := Subset.antisymm (by rintro _ ⟨p, hp, rfl⟩; exact hp.1.2) fun t ht => by obtain ⟨s, hs⟩ := fib t ht; exact ⟨_, hs, rfl⟩
      rw [this]; exact isPreconnected_Icc
    · refine OrdConnected.isPreconnected ⟨fun a ha b hb c hc => ⟨⟨⟨ha.1.1.1.trans hc.1, hc.2.trans hb.1.1.2⟩, ha.1.2⟩, fun s' hs t' ht' e d => ⟨fun k => ?_, fun k => ?_⟩⟩⟩
      · exact ((ha.2 s' hs t' ht' e d).1 k).trans hc.1
      · exact hc.2.trans ((hb.2 s' hs t' ht' e d).2 k)
  -- the functions agree on `G`
  have opm : ∀ s ∈ I, m s ∈ D → {x | m x ∈ D} ∈ 𝓝[I] s := fun s hs hd => (hm s hs).preimage_mem_nhdsWithin (hD.mem_nhds hd)
  have opn : ∀ s ∈ I, n s ∈ D → {x | n x ∈ D} ∈ 𝓝[I] s := fun s hs hd => (hn s hs).preimage_mem_nhdsWithin (hD.mem_nhds hd)
  have agree : ∀ p ∈ G, h (m p.1) = h (n p.2) := by
    rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, H⟩
    show h (m s) = h (n t)
    replace hs : s ∈ I := hs
    replace ht : t ∈ I := ht
    by_cases dt : n t ∈ D
    · obtain ⟨⟨s₀, hs₀, e₀⟩, -⟩ : n t ∈ m '' I ∩ D := same ▸ ⟨⟨t, ht, rfl⟩, dt⟩
      suffices s = s₀ by rw [this, e₀]
      have pick : ∀ s' ∈ I, m s' ∈ D → ∃ t' ∈ I, m s' = n t' ∧ n t' ∈ D := fun s' h3 h4 => by
        obtain ⟨⟨t', h5, h6⟩, h7⟩ : m s' ∈ n '' I ∩ D := same ▸ ⟨⟨s', h3, rfl⟩, h4⟩
        exact ⟨t', h5, h6.symm, h6 ▸ h7⟩
      rcases lt_trichotomy s s₀ with k | k | k
      · obtain ⟨s', h3, h4, h5⟩ := near_left (opm s₀ hs₀ (e₀ ▸ dt)) k hs.1 hs₀.2
        obtain ⟨t', h6, h7, h8⟩ := pick s' h5 h4
        have := order s' h5 s₀ hs₀ t' h6 t ht h4 (e₀ ▸ dt) h7 e₀ h3.2
        exact absurd ((H s' h5 t' h6 h7 h8).1 this) h3.1.not_ge
      · exact k
      · obtain ⟨s', h3, h4, h5⟩ := near_right (opm s₀ hs₀ (e₀ ▸ dt)) k hs₀.1 hs.2
        obtain ⟨t', h6, h7, h8⟩ := pick s' h5 h4
        have := order s₀ hs₀ s' h5 t ht t' h6 (e₀ ▸ dt) h4 e₀ h7 h3.1
        exact absurd ((H s' h5 t' h6 h7 h8).2 this) h3.2.not_ge
    · by_cases ds : m s ∈ D
      · obtain ⟨⟨t₀, ht₀, e₀⟩, -⟩ : m s ∈ n '' I ∩ D := same ▸ ⟨⟨s, hs, rfl⟩, ds⟩
        have d₀ : n t₀ ∈ D := e₀ ▸ ds
        have pick : ∀ t' ∈ I, n t' ∈ D → ∃ s' ∈ I, m s' = n t' := fun t' h3 h4 => by
          obtain ⟨⟨s', h5, h6⟩, -⟩ : n t' ∈ m '' I ∩ D := same ▸ ⟨⟨t', h3, rfl⟩, h4⟩
          exact ⟨s', h5, h6⟩
        exfalso
        rcases lt_trichotomy t₀ t with k | k | k
        · obtain ⟨t', h3, h4, h5⟩ := near_right (opn t₀ ht₀ d₀) k ht₀.1 ht.2
          obtain ⟨s', h6, h7⟩ := pick t' h5 h4
          exact absurd ((H s' h6 t' h5 h7 h4).1 h3.2) (order' s hs s' h6 t₀ ht₀ t' h5 d₀ h4 e₀.symm h7 h3.1).not_ge
        · exact dt (k ▸ d₀)
        · obtain ⟨t', h3, h4, h5⟩ := near_left (opn t₀ ht₀ d₀) k ht.1 ht₀.2
          obtain ⟨s', h6, h7⟩ := pick t' h5 h4
          exact absurd ((H s' h6 t' h5 h7 h4).2 h3.1) (order' s' h6 s hs t' h5 t₀ ht₀ h4 d₀ h7 e₀.symm h3.2).not_ge
      · rw [h1 s hs ds, h2 t ht dt]
  have z0 : ((0 : ℝ), (0 : ℝ)) ∈ G := ⟨⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, fun s' hs t' ht' _ _ => ⟨fun k => absurd ht'.1 (not_le.2 k), fun _ => hs.1⟩⟩
  have z1 : ((1 : ℝ), (1 : ℝ)) ∈ G := ⟨⟨⟨zero_le_one, le_rfl⟩, zero_le_one, le_rfl⟩, fun s' hs t' ht' _ _ => ⟨fun _ => hs.2, fun k => absurd ht'.2 (not_le.2 k)⟩⟩
  refine int_const pG (k := fun p => U p.1 - V p.2) ?_ (fun p hp => ?_) z0 z1
  · exact (hU.comp continuousOn_fst fun p hp => hp.1.1).sub (hV.comp continuousOn_snd fun p hp => hp.1.2)
  · have h3 : h (n p.2) ≠ 0 := eV p.2 hp.1.2 ▸ Complex.exp_ne_zero _
    rw [Complex.exp_sub, eU p.1 hp.1.1, eV p.2 hp.1.2, agree p hp, div_self h3]

end IGBlueprint.Lib.N11_4Tgl
