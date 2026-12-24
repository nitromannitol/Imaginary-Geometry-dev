import IGBlueprint.Lib.N11_4RnoHgt

/-! # Node 11.4, `NearOrd`: `RimStep` from its three parts

`rimStep_of`: the boundary of a component from the boundary values at one time (`StandStep`), the seen points (`FlowStep`) and the limits at the
other points (`ShoreStep`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Rno

open IGBlueprint
open IGBlueprint.Lib.N11_1Rep (off tail Mean Piece exists_piece frames values isOpen_off pt_mem_cut mem_off)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinGeo (pt_inj pt_open)
open IGBlueprint.Lib.N11_1FinCur (cutE)

variable {w : Word} {a : Stage} {T τ : ℝ≥0∞} {O : Set ℂ} {Y : ℂ → ℂ} {l : ℂ → ℝ} {v c : ℝ≥0 → ℝ} {k : ℝ}

theorem marks_fin (w : Word) : w.marks.Finite := N4_1.marks_finite w

namespace Site

variable (h : Site w a T τ O Y l v c)

include h

/-- **The rim of a component.** -/
theorem rim {m : ℂ → ℝ} {b : ℂ → ℝ} {Bad₀ : Finset ℝ} {ht₀ : ℝ → ℝ} (ho : w.ordered) (hO : ∃ z ∈ off (cutE a T), O = connectedComponentIn (off (cutE a T)) z)
    (hT0 : 0 < T) (hm : Mean k w a T m) (hP : Piece k w a T O τ Y b l Bad₀ ht₀ v c) :
    ∃ Y b l Bad ht G θ L R, Rim k (cSide k Real.pi) (cSide k 0) w a T O m Y b l Bad ht G θ L R := by
  classical
  have hoff : O ⊆ off (cutE a T) := by obtain ⟨z, -, rfl⟩ := hO; exact connectedComponentIn_subset _ _
  have he := mean_piece h.fine hT0 h.le hm hoff hP
  have hb := fun z (hz : z ∈ O) => mean_lim hP hz
  choose G hG hG' using h.shore.land
  obtain ⟨E, hE⟩ := h.flow.fin
  -- the exceptional limits
  set Γ : Set Sph := insert (pt (a.η T.toNNReal)) (insert (pt (a.η τ.toNNReal)) (realPt '' w.marks)) with hΓ
  have hΓf : Γ.Finite := (((marks_fin w).image _).insert _).insert _
  set B : Set ℝ := {x | ¬ Good a O Y τ x} ∪ {x | (∃ j, Is a O Y τ j x) ∧ G x ∈ Γ} with hB
  have hBf : B.Finite := by
    refine (E.finite_toSet.subset fun x hx => ?_).union ((hΓf.biUnion fun g _ => h.fib hG g).subset ?_)
    · by_contra hn; exact hx (hE x hn)
    · rintro x ⟨h1, h2⟩; exact mem_biUnion h2 ⟨h1, rfl⟩
  have hB' : ∀ x, x ∉ hBf.toFinset → (∃ j, Is a O Y τ j x) ∧ G x ∉ Γ := fun x hx => by
    rw [hBf.mem_toFinset] at hx
    have h1 : ∃ j, Is a O Y τ j x := of_good (by by_contra hn; exact hx (Or.inl hn))
    exact ⟨h1, fun h2 => hx (Or.inr ⟨h1, h2⟩)⟩
  set L : Set ℝ := {x | Is a O Y τ .l x} with hL
  set R : Set ℝ := {x | Is a O Y τ .r x} with hR
  have hLR : ∀ x ∈ L, x ∉ R := fun x h1 h2 => by cases h.is_uniq h1 h2
  -- the time
  set θ : ℝ → ℝ≥0 := fun x => if hx : ∃ u : ℝ≥0, (u : ℝ≥0∞) < T ∧ G x = pt (a.η u) then hx.choose else 0 with hθ
  have hθe : ∀ (x : ℝ) (u : ℝ≥0), (u : ℝ≥0∞) < T → G x = pt (a.η u) → θ x = u := fun x u h1 h2 => by
    have hx : ∃ u : ℝ≥0, (u : ℝ≥0∞) < T ∧ G x = pt (a.η u) := ⟨u, h1, h2⟩
    have h3 : θ x = hx.choose := by rw [hθ]; exact dite_eq_left hx
    rw [h3]
    exact h.eta_inj hx.choose_spec.1 h1 (pt_inj (hx.choose_spec.2.symm.trans h2))
  have side : ∀ {j : Kind}, (j = .l ∨ j = .r) → ∀ {s : ℝ≥0} {t : ℝ → ℝ≥0} {V : ℝ → ℝ} {x q : ℝ}, (s : ℝ≥0∞) < τ → Stand a s t V → View a O Y s x q →
      Kd a j s q → θ x = t q ∧ 0 < t q ∧ (t q : ℝ≥0∞) < T ∧ G x = pt (a.η (t q)) := fun {j} hj {s t V x q} a1 hS a2 a3 => by
    obtain ⟨b1, b2, b3⟩ := h.path_at hG hj a1 hS a2 a3
    exact ⟨hθe x _ (h.lt_T b3 a1) b1, b2, h.lt_T b3 a1, b1⟩
  -- the free points
  have fr : ∀ x ∉ hBf.toFinset, x ∉ L ∪ R → (Is a O Y τ .n x ∨ Is a O Y τ .p x) := fun x h1 h2 => by
    obtain ⟨⟨j, hj⟩, -⟩ := hB' x h1
    cases j
    · exact Or.inl hj
    · exact absurd (Or.inl hj) h2
    · exact absurd (Or.inr hj) h2
    · exact Or.inr hj
  have frv : ∀ {j : Kind}, (j = .n ∨ j = .p) → ∀ {s : ℝ≥0} {t : ℝ → ℝ≥0} {V : ℝ → ℝ} {x q r : ℝ}, (s : ℝ≥0∞) < τ → Stand a s t V → View a O Y s x q →
      Kd a j s q → G x = realPt r → r = V q := fun {j} hj {s t V x q r} a1 hS a2 a3 hr => by
    have := pt_inj (show pt (r : ℂ) = pt ((V q : ℝ) : ℂ) from hr.symm.trans (h.free_at hG hj a1 hS a2 a3).1)
    exact_mod_cast this
  have sgn : ∀ {x r : ℝ}, G x = realPt r → (Is a O Y τ .n x → r < 0) ∧ (Is a O Y τ .p x → 0 < r) := fun {x r} hr => by
    constructor
    · rintro ⟨s, q, a0, a1, a2, a3⟩
      obtain ⟨t, V, hS⟩ := h.st a0 a1
      rw [frv (Or.inl rfl) a1 hS a2 a3 hr]; exact hS.neg q a3
    · rintro ⟨s, q, a0, a1, a2, a3⟩
      obtain ⟨t, V, hS⟩ := h.st a0 a1
      rw [frv (Or.inr rfl) a1 hS a2 a3 hr]; exact hS.pos q a3
  have frp : ∀ x ∉ hBf.toFinset, x ∉ L ∪ R → ∃ r : ℝ, G x = realPt r ∧ r ∉ w.marks ∧ realPt r ∉ (cutE a T).trace := fun x h1 h2 => by
    have key : ∀ j : Kind, (j = .n ∨ j = .p) → Is a O Y τ j x → ∃ r : ℝ, G x = realPt r ∧ r ∉ w.marks ∧ realPt r ∉ (cutE a T).trace := by
      rintro j hj ⟨s, q, a0, a1, a2, a3⟩
      obtain ⟨t, V, hS⟩ := h.st a0 a1
      obtain ⟨b1, b2, b3⟩ := h.free_at hG hj a1 hS a2 a3
      have hng := (hB' x h1).2
      refine ⟨V q, b1, fun hmk => hng (b1 ▸ Or.inr (Or.inr (mem_image_of_mem _ hmk))), fun htr => ?_⟩
      obtain ⟨u, c1, c2⟩ := (pt_mem_cut h.fine h.le _).1 htr
      rcases b3 u c1 c2 with e | e
      · refine hng (Or.inl ?_)
        rw [b1, ← e, ENNReal.toNNReal_coe, c2]; rfl
      · refine hng (Or.inr (Or.inl ?_))
        rw [b1, ← e, ENNReal.toNNReal_coe, c2]; rfl
    exact (fr x h1 h2).elim (key _ (Or.inl rfl)) (key _ (Or.inr rfl))
  have hΓt : ∀ g ∈ Γ, ∀ r : ℝ, g = realPt r → r ∈ w.marks ∨ realPt r ∈ (cutE a T).trace := by
    rintro g (rfl | rfl | ⟨r', hr', rfl⟩) r hr
    · right; rw [← hr]; exact (pt_mem_cut h.fine h.le _).2 ⟨_, ENNReal.coe_toNNReal_le_self, rfl⟩
    · right; rw [← hr]; exact (pt_mem_cut h.fine h.le _).2 ⟨_, ENNReal.coe_toNNReal_le_self.trans h.last.le, rfl⟩
    · left
      have : r' = r := by have := pt_inj (show pt (r' : ℂ) = pt (r : ℂ) from hr); exact_mod_cast this
      rwa [← this]
  -- the heights
  set ht : ℝ → ℝ := fun x => if x ∈ L then cSide k Real.pi else if x ∈ R then cSide k 0 else
    if hx : ∃ r : ℝ, G x = realPt r then w.heights k hx.choose else 0 with hht
  have htf : ∀ (x r : ℝ), x ∉ L ∪ R → G x = realPt r → ht x = w.heights k r := fun x r h1 h2 => by
    have hx : ∃ r : ℝ, G x = realPt r := ⟨r, h2⟩
    have h3 : hx.choose = r := by
      have := pt_inj (show pt (hx.choose : ℂ) = pt (r : ℂ) from hx.choose_spec.symm.trans h2); exact_mod_cast this
    simp only [hht]
    rw [ite_eq_right fun h => h1 (Or.inl h), ite_eq_right fun h => h1 (Or.inr h), dite_eq_left hx, h3]
  have htL : ∀ x ∈ L, ht x = cSide k Real.pi := fun x hx => ite_eq_left hx
  have htR : ∀ x ∈ R, ht x = cSide k 0 := fun x hx => by
    simp only [hht]; rw [ite_eq_right fun h => hLR x h hx, ite_eq_left hx]
  have hdat : ∀ x ∉ hBf.toFinset, Tendsto b (𝓝[H] (x : ℂ)) (𝓝 (ht x)) := fun x hx => by
    by_cases h1 : x ∈ L
    · rw [htL x h1]; exact h.side_lim ho hb (Or.inl ⟨rfl, rfl⟩) h1
    by_cases h2 : x ∈ R
    · rw [htR x h2]; exact h.side_lim ho hb (Or.inr ⟨rfl, rfl⟩) h2
    · have h3 : x ∉ L ∪ R := fun hh => hh.elim h1 h2
      obtain ⟨r, c1, c2, c3⟩ := frp x hx h3
      rw [htf x r h3 c1]; exact h.free_lim hO hT0 hm he hG c1 c2 c3
  have nl : ∀ {x y : ℝ}, Is a O Y τ .n x → y ∈ L ∪ R → x < y := fun {x y} hx hy => by
    rcases hy with hy | hy
    · exact h.lt_of hx hy fun s q q' h1 h2 => (h.kd_lt).1 h1 (Or.inl h2)
    · exact h.lt_of hx hy fun s q q' h1 h2 => (h.kd_lt).1 h1 (Or.inr (Or.inl h2))
  have pl : ∀ {x y : ℝ}, Is a O Y τ .p x → y ∈ L ∪ R → y < x := fun {x y} hx hy => by
    rcases hy with hy | hy
    · exact h.lt_of hy hx fun s q q' h1 h2 => (h.kd_lt).2.1 h1 (Or.inr h2)
    · exact h.lt_of hy hx fun s q q' h1 h2 => (h.kd_lt).2.2 h1 h2
  refine ⟨Y, b, l, hBf.toFinset, ht, G, θ, L, R, ⟨h.frame.diff, h.frame.bij, fun C hC => ⟨(hP.dat C hC).harm, (hP.dat C hC).le, hdat⟩, h.frame.lift, he,
      fun x hx hx' => N11_1Rep.free w a T τ O Y l v c h.fine hT0 h.le hO h.last h.frame x hx hx'⟩,
    hG, h.shore.top, fun x h1 h2 h3 => ?_, fun x h1 h2 => ?_, fun x y hxy hD => ?_, fun x _ hx => htL x hx, fun x _ hx => htR x hx, fun x hx r hr => ?_,
    h.is_open (Or.inl rfl), h.is_open (Or.inr rfl), fun x hx y hy => h.lt_of hx hy fun s q q' h1 h2 => (h.kd_lt).2.1 h1 (Or.inl h2),
    fun x _ y _ hx hy hxy => ?_, fun x _ y _ hx hy hxy => ?_, fun x h1 y h2 h3 h4 r r' hr hr' hxy => ?_, fun x h1 y hy h2 r hr hr0 => ?_,
    fun x h1 y hy h2 r hr hr0 => ?_⟩
  · -- free
    have h4 : x ∉ L ∪ R := fun hh => hh.elim h2 h3
    obtain ⟨r, c1, c2, c3⟩ := frp x h1 h4
    exact ⟨r, c1, c2, c3, htf x r h4 c1⟩
  · -- strand
    have key : ∀ j : Kind, (j = .l ∨ j = .r) → Is a O Y τ j x → 0 < θ x ∧ (θ x : ℝ≥0∞) < T ∧ G x = pt (a.η (θ x)) := by
      rintro j hj ⟨s, q, a0, a1, a2, a3⟩
      obtain ⟨t, V, hS⟩ := h.st a0 a1
      obtain ⟨b1, b2, b3, b4⟩ := side hj a1 hS a2 a3
      rw [b1]; exact ⟨b2, b3, b4⟩
    obtain ⟨b1, b2, b3⟩ := h2.elim (key _ (Or.inl rfl)) (key _ (Or.inr rfl))
    exact ⟨b1, b2, b3, fun _ e => (hB' x h1).2 (Or.inl (by rw [e]; exact b3))⟩
  · -- dens
    have key : ∀ j : Kind, (j = .l ∨ j = .r) → (∀ u ∈ Ioo x y, Is a O Y τ j u) → ∃ u ∈ Ioo x y, u ∉ hBf.toFinset ∧ 0 < (a.η (θ u)).im := fun j hj hs => by
      obtain ⟨u₀, hu₀⟩ := ((Ioo_infinite hxy).sdiff hBf).nonempty
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.sdiff hBf.isClosed) u₀ hu₀
      obtain ⟨s, q, a0, a1, a2, a3⟩ := hs u₀ hu₀.1
      obtain ⟨t, V, hS⟩ := h.st a0 a1
      obtain ⟨δ, hδ, hd⟩ := h.flow.hit s u₀ q a1 a2 ε hε
      obtain ⟨y', hy', hsub, hk⟩ : ∃ y' > q, y' ≤ q + δ ∧ ∀ z ∈ Ioo q y', Kd a j s z := by
        rcases hj with rfl | rfl <;> simp only [Kd] at a3 ⊢
        · exact ⟨min (q + δ) 0, lt_min (by linarith) a3.2, min_le_left _ _, fun z hz => ⟨a3.1.trans hz.1, hz.2.trans_le (min_le_right _ _)⟩⟩
        · exact ⟨min (q + δ) (hi a s), lt_min (by linarith) a3.2, min_le_left _ _, fun z hz => ⟨a3.1.trans hz.1, hz.2.trans_le (min_le_right _ _)⟩⟩
      obtain ⟨z, hz, hz'⟩ := hS.dens q y' hy' (by
        rcases hj with rfl | rfl <;> simp only [Kd] at hk
        · exact Or.inl fun z hz => hk z hz
        · exact Or.inr fun z hz => hk z hz)
      obtain ⟨u, hu, hu'⟩ := hd z (by rw [abs_of_pos (by linarith [hz.1])]; linarith [hz.2])
      have hm : u ∈ Ioo x y \ B := hball (by rw [mem_ball, Real.dist_eq]; exact hu)
      refine ⟨u, hm.1, fun hh => hm.2 (hBf.mem_toFinset.1 hh), ?_⟩
      rw [(side hj a1 hS hu' (hk z hz)).1]; exact hz'
    rcases hD with hD | hD
    · exact key _ (Or.inl rfl) fun u hu => hD hu
    · exact key _ (Or.inr rfl) fun u hu => hD hu
  · -- bad
    rcases hBf.mem_toFinset.1 hx with h1 | ⟨-, h1⟩
    · exact Or.inr (h.real_on hG h1 hr)
    · exact hΓt _ h1 r hr
  · -- incL
    obtain ⟨s, q, q', a0, a1, a2, a3, a4, a5⟩ := h.two hx hy
    obtain ⟨t, V, hS⟩ := h.st a0 a1
    rw [(side (Or.inl rfl) a1 hS a2 a3).1, (side (Or.inl rfl) a1 hS a4 a5).1]
    exact hS.incL a3 a5 (h.flow.ord s x y q q' a1 a2 a4 hxy)
  · -- decR
    obtain ⟨s, q, q', a0, a1, a2, a3, a4, a5⟩ := h.two hx hy
    obtain ⟨t, V, hS⟩ := h.st a0 a1
    rw [(side (Or.inr rfl) a1 hS a2 a3).1, (side (Or.inr rfl) a1 hS a4 a5).1]
    exact hS.decR a3 a5 (h.flow.ord s x y q q' a1 a2 a4 hxy)
  · -- mono
    rcases fr x h1 h3 with k1 | k1 <;> rcases fr y h2 h4 with k2 | k2
    · obtain ⟨s, q, q', a0, a1, a2, a3, a4, a5⟩ := h.two k1 k2
      obtain ⟨t, V, hS⟩ := h.st a0 a1
      rw [frv (Or.inl rfl) a1 hS a2 a3 hr, frv (Or.inl rfl) a1 hS a4 a5 hr']
      exact hS.monoL a3 a5 (h.flow.ord s x y q q' a1 a2 a4 hxy)
    · exact ((sgn hr).1 k1).trans ((sgn hr').2 k2)
    · exact absurd (h.lt_of k2 k1 fun s q q' e1 e2 => (h.kd_lt).1 e1 (Or.inr (Or.inr e2))) hxy.not_gt
    · obtain ⟨s, q, q', a0, a1, a2, a3, a4, a5⟩ := h.two k1 k2
      obtain ⟨t, V, hS⟩ := h.st a0 a1
      rw [frv (Or.inr rfl) a1 hS a2 a3 hr, frv (Or.inr rfl) a1 hS a4 a5 hr']
      exact hS.monoR a3 a5 (h.flow.ord s x y q q' a1 a2 a4 hxy)
  · -- neg
    exact nl ((fr x h1 h2).resolve_right fun k1 => hr0.not_gt ((sgn hr).2 k1)) hy
  · -- pos
    exact pl ((fr x h1 h2).resolve_left fun k1 => hr0.not_gt ((sgn hr).1 k1)) hy

end Site

/-- The empty record. -/
theorem rim_zero (hk : ordinary k) (hw : w.ready) (ha : Fine w a) {m : ℂ → ℝ} (hm : Mean k w a 0 m) (cL cR : ℝ) :
    ∃ Y b l Bad ht G θ L R, Rim k cL cR w a 0 H m Y b l Bad ht G θ L R := by
  have hoff : off (cutE a 0) = H := by
    ext z
    rw [mem_off ha zero_le]
    refine ⟨fun h => h.1, fun h => ⟨h, fun t ht e => ?_⟩⟩
    have h1 : t = 0 := by simpa using ht
    rw [h1, ha.traced.generated.1.1] at e
    exact lt_irrefl (0 : ℝ) (by have : 0 < z.im := h; rwa [← e] at this)
  have h0 : ∀ r : ℝ, realPt r ∈ (cutE a 0).trace ↔ r = 0 := fun r => by
    rw [show realPt r = pt (r : ℂ) from rfl, pt_mem_cut ha zero_le]
    constructor
    · rintro ⟨t, h1, h2⟩
      have h3 : t = 0 := by simpa using h1
      rw [h3, ha.traced.generated.1.1] at h2
      exact_mod_cast h2.symm
    · rintro rfl
      exact ⟨0, by simp, by rw [ha.traced.generated.1.1]; simp⟩
  have hinv : ∀ ζ ∈ H, invFunOn id H ζ = ζ := fun ζ hζ => invFunOn_eq (f := id) ⟨ζ, hζ, rfl⟩
  obtain ⟨-, -, hms⟩ := N4_1.mean_spec' k w
  have hGl : ∀ x : ℝ, Tendsto (fun ζ => pt (invFunOn id H ζ)) (𝓝[H] (x : ℂ)) (𝓝 (realPt x)) := fun x => by
    refine ((pt_open.continuous.continuousAt.tendsto (x := (x : ℂ))).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [hinv ζ hζ]
  refine ⟨id, w.mean k, fun _ => 0, insert 0 (marks_fin w).toFinset, w.heights k, realPt, fun _ => 0, ∅, ∅,
    ⟨differentiableOn_id, bijOn_id _, fun B hB => ⟨(N11_1Rep.word_dat hk.1 hw.1 hB).harm, (N11_1Rep.word_dat hk.1 hw.1 hB).le, fun x hx => hms x fun h =>
      hx (Finset.mem_insert_of_mem ((marks_fin w).mem_toFinset.2 h))⟩, ⟨continuousOn_const, fun z _ => ?_⟩, fun z hz => ?_, fun x _ _ => ?_⟩,
    hGl, ⟨pole, ?_⟩, fun x hx _ _ => ⟨x, rfl, fun h => hx (Finset.mem_insert_of_mem ((marks_fin w).mem_toFinset.2 h)), fun h =>
      hx (Finset.mem_insert.2 (Or.inl ((h0 x).1 h))), rfl⟩, by simp, fun x y hxy h => ?_, by simp, by simp, fun x hx r hr => ?_, isOpen_empty, isOpen_empty,
    by simp, by simp, by simp, fun x _ y _ _ _ r r' hr hr' hxy => ?_, by simp, by simp⟩
  · rw [deriv_id]
    exact ⟨one_ne_zero, by simp [cis]⟩
  · rw [hm.at_zero ha (hoff ▸ hz)]; simp
  · exact ⟨tendsto_const_nhds, 1, one_pos, inter_subset_right, id, differentiableOn_id, injOn_id _, fun _ _ => rfl, fun t _ => Complex.ofReal_im t⟩
  · have h1 : Tendsto (fun ζ : ℂ => pt ζ) (cocompact ℂ) (𝓝 pole) := by
      rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
    refine (h1.mono_left inf_le_left).congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
    rw [hinv ζ hζ]
  · obtain ⟨z, hz⟩ := nonempty_Ioo.2 hxy
    exact absurd (h.elim (fun h => h hz) fun h => h hz) (notMem_empty z)
  · have e : x = r := by have := pt_inj (show pt (x : ℂ) = pt (r : ℂ) from hr); exact_mod_cast this
    subst e
    rcases Finset.mem_insert.1 hx with h | h
    · exact Or.inr ((h0 x).2 h)
    · exact Or.inl ((marks_fin w).mem_toFinset.1 h)
  · have e : x = r := by have := pt_inj (show pt (x : ℂ) = pt (r : ℂ) from hr); exact_mod_cast this
    have e' : y = r' := by have := pt_inj (show pt (y : ℂ) = pt (r' : ℂ) from hr'); exact_mod_cast this
    rwa [← e, ← e']

/-- **The boundary of the components off a record, from the three parts.** -/
theorem rimStep_of (h1 : StandStep) (h2 : FlowStep) (h3 : ShoreStep) : RimStep := by
  intro k hk
  refine ⟨cSide k Real.pi, cSide k 0, fun w a T m hw ha hT hm z₀ hz₀ => ?_⟩
  have hO : IsOpen (connectedComponentIn (off (cutE a T)) z₀) := (isOpen_off _).connectedComponentIn
  have hH : connectedComponentIn (off (cutE a T)) z₀ ⊆ H := (connectedComponentIn_subset _ _).trans fun _ h => h.1
  rcases eq_zero_or_pos T with rfl | hT0
  · have hoff : off (cutE a 0) = H := by
      ext z
      rw [mem_off ha zero_le]
      refine ⟨fun h => h.1, fun h => ⟨h, fun t ht e => ?_⟩⟩
      have h1 : t = 0 := by simpa using ht
      rw [h1, ha.traced.generated.1.1] at e
      exact lt_irrefl (0 : ℝ) (by have : 0 < z.im := h; rwa [← e] at this)
    have hc : connectedComponentIn (off (cutE a 0)) z₀ = H := by
      rw [hoff] at hz₀ ⊢
      exact (convex_halfSpace_im_gt 0).isPreconnected.connectedComponentIn hz₀
    rw [hc]
    exact rim_zero hk hw ha hm _ _
  · obtain ⟨τ, Y, b, l, Bad, bv, v, c, hP⟩ := exists_piece frames values hk hw ha hT0 hT hz₀
    have hS : Site w a T τ (connectedComponentIn (off (cutE a T)) z₀) Y l v c := ⟨ha, hT, hO, hH, hP.last, hP.frame, h1,
      h2 w a T τ _ Y l v c ha hT0 hT ⟨z₀, hz₀, rfl⟩ hP.last hP.frame, h3 h1 h2 w a T τ _ Y l v c ha hT0 hT ⟨z₀, hz₀, rfl⟩ hP.last hP.frame⟩
    exact hS.rim hw.1 ⟨z₀, hz₀, rfl⟩ hT0 hm hP

end IGBlueprint.Lib.N11_4Rno
