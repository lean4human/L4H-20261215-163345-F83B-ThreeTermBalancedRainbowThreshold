import Target
import Mathlib.Tactic

/-!
Every coloring of `3 n` consecutive integers with three colors of size `n` has a rainbow progression
of three terms. The plan follows Jungić and Radoičić: a coloring without rainbow progressions has a
dominant color, one of the other two colors has no two consecutive elements, and a count finishes.
-/

/-- No rainbow progression of three terms below `N`. -/
def Free (c : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ x y z, x < y → x + z = 2 * y → z < N → c x = c y ∨ c x = c z ∨ c y = c z

theorem Free.reflect {c : ℕ → ℕ} {N : ℕ} (h : Free c N) : Free (fun x => c (N - 1 - x)) N := by
  intro x y z hxy hs hz
  have := h (N - 1 - z) (N - 1 - y) (N - 1 - x) (by omega) (by omega) (by omega)
  simp only
  omega

theorem last_before (P : ℕ → Prop) {a b : ℕ} (hab : a < b) (ha : P a) :
    ∃ q, a ≤ q ∧ q < b ∧ P q ∧ ∀ x, q < x → x < b → ¬P x := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hb : P b
    · exact ⟨b, by omega, by omega, hb, fun x h1 h2 => by omega⟩
    · have h1 : a < b := by
        rcases Nat.lt_or_ge a b with h | h
        · exact h
        · have : a = b := by omega
          exact absurd (this ▸ ha) hb
      obtain ⟨q, h2, h3, h4, h5⟩ := ih h1
      refine ⟨q, h2, by omega, h4, fun x h6 h7 => ?_⟩
      rcases Nat.lt_or_ge x b with h | h
      · exact h5 x h6 h
      · have : x = b := by omega
        rwa [this]

theorem first_after (P : ℕ → Prop) {a b : ℕ} (hab : a < b) (hb : P b) :
    ∃ s, a < s ∧ s ≤ b ∧ P s ∧ ∀ x, a < x → x < s → ¬P x := by
  classical
  have hex : ∃ s, a < s ∧ P s := ⟨b, hab, hb⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨hab, hb⟩, (Nat.find_spec hex).2,
    fun x h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩⟩

/-- First half of the analysis of a gap between two consecutive elements of one color. -/
theorem gap_shape {c : ℕ → ℕ} {N p r : ℕ} (hv : ∀ x, c x < 3) (h : Free c N) (hr : r < N)
    (hp : 2 ≤ p) (hpr : p < r) (e : c p = c r) (h1 : c (p + 1) ≠ c p) (h2 : c (r - 1) ≠ c p)
    (h3 : c (r - 1) ≠ c (p + 1)) (hno : ∀ x, p < x → x < r → c x ≠ c p) :
    (∃ q, p < q ∧ q + 2 < r ∧ ∀ x, q < x → x < r → c x = c (r - 1)) ∧
    (∃ s, p + 2 < s ∧ s < r ∧ ∀ x, p < x → x < s → c x = c (p + 1)) ∧ c (p - 1) = c (p + 1) := by
  have v1 := hv p
  have v2 := hv (p + 1)
  have v3 := hv (r - 1)
  have hr1 : p + 1 < r := by
    rcases Nat.lt_or_ge (p + 1) r with h | h
    · exact h
    · have : r = p + 1 := by omega
      rw [this] at e
      omega
  obtain ⟨q, q1, q2, q3, q4⟩ := last_before (fun x => c x = c (p + 1)) hr1 rfl
  have hB : ∀ x, q < x → x < r → c x = c (r - 1) := by
    intro x hx1 hx2
    have k1 := q4 x hx1 hx2
    have k2 := hno x (by omega) hx2
    have k3 := hv x
    omega
  have hqr : q ≠ r - 1 := by
    intro hq
    rw [hq] at q3
    omega
  have s1 : (q + r) % 2 = 1 := by
    by_contra hc
    have k1 := h q ((q + r) / 2) r (by omega) (by omega) hr
    have k2 := hB ((q + r) / 2) (by omega) (by omega)
    omega
  have s2 : q ≠ p + 1 := by
    intro hq
    have k1 := h p (p + 1) (p + 2) (by omega) (by omega) (by omega)
    have k2 := hB (p + 2) (by omega) (by omega)
    omega
  have s3 : c (q - 1) = c (r - 1) := by
    have k1 := h (q - 1) ((q - 1 + r) / 2) r (by omega) (by omega) hr
    have k2 := hB ((q - 1 + r) / 2) (by omega) (by omega)
    have k3 := hno (q - 1) (by omega) (by omega)
    have k4 := hv (q - 1)
    omega
  obtain ⟨s, t1, t2, t3, t4⟩ :=
    first_after (fun x => c x = c (r - 1)) (a := p) (b := q - 1) (by omega) s3
  have hR : ∀ x, p < x → x < s → c x = c (p + 1) := by
    intro x hx1 hx2
    have k1 := t4 x hx1 hx2
    have k2 := hno x hx1 (by omega)
    have k3 := hv x
    omega
  have hs1 : s ≠ p + 1 := by
    intro hs
    rw [hs] at t3
    omega
  have s4 : (p + s) % 2 = 1 := by
    by_contra hc
    have k1 := h p ((p + s) / 2) s (by omega) (by omega) (by omega)
    have k2 := hR ((p + s) / 2) (by omega) (by omega)
    omega
  have s5 : c (p - 1) = c (p + 1) := by
    have k1 := h (p - 1) ((p - 1 + s) / 2) s (by omega) (by omega) (by omega)
    have k2 := hR ((p - 1 + s) / 2) (by omega) (by omega)
    have k3 := h (p - 1) p (p + 1) (by omega) (by omega) (by omega)
    have k4 := hv (p - 1)
    omega
  exact ⟨⟨q, by omega, by omega, hB⟩, ⟨s, by omega, by omega, hR⟩, s5⟩

/-- Two consecutive elements of one color, with different other colors next to them inside the gap,
force a rainbow progression if two more positions exist on the left. -/
theorem gap_rainbow {c : ℕ → ℕ} {N p r : ℕ} (hv : ∀ x, c x < 3) (h : Free c N) (hr : r < N)
    (hp : 2 ≤ p) (hpr : p < r) (e : c p = c r) (h1 : c (p + 1) ≠ c p) (h2 : c (r - 1) ≠ c p)
    (h3 : c (r - 1) ≠ c (p + 1)) (hno : ∀ x, p < x → x < r → c x ≠ c p) : False := by
  have v1 := hv p
  have v2 := hv (p + 1)
  have v3 := hv (r - 1)
  obtain ⟨⟨q, q1, q2, hB⟩, ⟨s, t1, t2, hR⟩, s5⟩ := gap_shape hv h hr hp hpr e h1 h2 h3 hno
  have s6 : (p + r) % 2 = 0 := by
    by_contra hc
    have k1 := h p ((p - 1 + r) / 2) (r - 1) (by omega) (by omega) (by omega)
    have k2 := h (p - 1) ((p - 1 + r) / 2) r (by omega) (by omega) hr
    have k3 := hno ((p - 1 + r) / 2) (by omega) (by omega)
    have k4 := hv ((p - 1 + r) / 2)
    omega
  have s7 : c (r - 2) = c (r - 1) := hB (r - 2) (by omega) (by omega)
  have s8 : c (p - 2) = c p := by
    have k1 := h (p - 2) (p - 1) p (by omega) (by omega) (by omega)
    have k2 := h p ((p + r - 2) / 2) (r - 2) (by omega) (by omega) (by omega)
    have k3 := h (p - 2) ((p + r - 2) / 2) r (by omega) (by omega) hr
    have k4 := hno ((p + r - 2) / 2) (by omega) (by omega)
    have k5 := hv ((p + r - 2) / 2)
    have k6 := hv (p - 2)
    omega
  have hlast : c (p + 2 * ((r - 2 - p) / 2)) = c (r - 1) := by
    rw [show p + 2 * ((r - 2 - p) / 2) = r - 2 by omega]
    exact s7
  obtain ⟨k, k1, k2, k3, k4⟩ := first_after (fun x => c (p + 2 * x) = c (r - 1)) (a := 1)
    (by
      by_contra hc
      have h5 : (r - 2 - p) / 2 = 1 := by omega
      rw [h5] at hlast
      change c (p + 2) = c (r - 1) at hlast
      have := hR (p + 2) (by omega) (by omega)
      omega) hlast
  have hmidR : ∀ j, 0 < j → j < k → c (p + 2 * j) = c (p + 1) := by
    intro j hj1 hj2
    rcases Nat.lt_or_ge 1 j with h5 | h5
    · have m1 := k4 j h5 hj2
      have m2 := hno (p + 2 * j) (by omega) (by omega)
      have m3 := hv (p + 2 * j)
      omega
    · have : j = 1 := by omega
      rw [this]
      exact hR (p + 2) (by omega) (by omega)
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' k
  · have m1 := hmidR j (by omega) (by omega)
    have m2 := h p (p + 2 * j) (p + 2 * k) (by omega) (by omega) (by omega)
    omega
  · have m1 := hmidR j (by omega) (by omega)
    have m2 := h (p - 2) (p + 2 * j) (p + 2 * k) (by omega) (by omega) (by omega)
    omega

/-- All three kinds of color changes occur between `p` and `r`. -/
def AllChanges (c : ℕ → ℕ) (p r : ℕ) : Prop :=
  ∀ g < 3, ∃ i, p ≤ i ∧ i < r ∧ c i ≠ c (i + 1) ∧ c i ≠ g ∧ c (i + 1) ≠ g

theorem shortest_window {c : ℕ → ℕ} {N : ℕ} (hv : ∀ x, c x < 3) (h0 : AllChanges c 0 N) :
    ∃ p r, p < r ∧ r ≤ N ∧ c p = c r ∧ c (p + 1) ≠ c p ∧ c (r - 1) ≠ c p ∧
      c (r - 1) ≠ c (p + 1) ∧ ∀ x, p < x → x < r → c x ≠ c p := by
  classical
  have hex : ∃ L p, p + L ≤ N ∧ AllChanges c p (p + L) := ⟨N, 0, by omega, by rwa [Nat.zero_add]⟩
  obtain ⟨p, hpN, hT⟩ := Nat.find_spec hex
  have hmin := fun L => Nat.find_min hex (m := L)
  set L := Nat.find hex
  have hL : 0 < L := by
    obtain ⟨i, i1, i2, _⟩ := hT 0 (by omega)
    omega
  have n1 : ¬AllChanges c (p + 1) (p + L) := by
    intro hc
    exact hmin (L - 1) (by omega) ⟨p + 1, by omega, by
      rwa [show p + 1 + (L - 1) = p + L by omega]⟩
  have n2 : ¬AllChanges c p (p + L - 1) := by
    intro hc
    exact hmin (L - 1) (by omega) ⟨p, by omega, by
      rwa [show p + (L - 1) = p + L - 1 by omega]⟩
  obtain ⟨r, hr⟩ : ∃ r, r = p + L := ⟨_, rfl⟩
  rw [← hr] at hT n1 n2 hpN
  unfold AllChanges at n1 n2
  push Not at n1 n2
  obtain ⟨g1, g1v, u1⟩ := n1
  obtain ⟨g2, g2v, u2⟩ := n2
  have a1 : c p ≠ c (p + 1) ∧ c p ≠ g1 ∧ c (p + 1) ≠ g1 := by
    obtain ⟨i, i1, i2, i3, i4, i5⟩ := hT g1 g1v
    by_cases hi : i = p
    · rw [hi] at i3 i4 i5
      exact ⟨i3, i4, i5⟩
    · exact absurd (u1 i (by omega) i2 i3 i4) i5
  have a2 : c (r - 1) ≠ c r ∧ c (r - 1) ≠ g2 ∧ c r ≠ g2 := by
    obtain ⟨i, i1, i2, i3, i4, i5⟩ := hT g2 g2v
    by_cases hi : i + 1 = r
    · rw [hi] at i3 i5
      rw [show r - 1 = i by omega]
      exact ⟨i3, i4, i5⟩
    · exact absurd (u2 i i1 (by omega) i3 i4) i5
  obtain ⟨a3, a4, a5⟩ := a1
  obtain ⟨a6, a7, a8⟩ := a2
  have w1 := hv p
  have w2 := hv (p + 1)
  have w3 := hv (r - 1)
  have w4 := hv r
  have hg : g1 ≠ g2 := by
    intro hg
    have hpr : r = p + 1 := by
      by_contra hne
      exact a5 (u2 p (by omega) (by omega) a3 (by omega) |>.trans hg.symm)
    obtain ⟨i, i1, i2, i3, i4, i5⟩ := hT ((g1 + 1) % 3) (by omega)
    have hi : i = p := by omega
    rw [hi] at i3 i4 i5
    omega
  obtain ⟨g0, g0v⟩ : ∃ g0, g0 + g1 + g2 = 3 := ⟨3 - g1 - g2, by omega⟩
  obtain ⟨i, i1, i2, i3, i4, i5⟩ := hT g0 (by omega)
  have y1 := hv i
  have y2 := hv (i + 1)
  have hip : i ≠ p := by
    intro hi
    rw [hi] at i3 i4 i5 y1 y2
    omega
  have hir : i + 1 ≠ r := by
    intro hi
    rw [hi] at i3 i5 y2
    rw [show r - 1 = i by omega] at a6 a7
    omega
  have step : ∀ x, p < x → x + 1 < r → (c x ≠ g0 ↔ c (x + 1) ≠ g0) := by
    intro x hx1 hx2
    have z1 := hv x
    have z2 := hv (x + 1)
    by_cases hx : c x = c (x + 1)
    · rw [hx]
    · have z3 := u1 x (by omega) (by omega) hx
      have z4 := u2 x (by omega) (by omega) hx
      omega
  have right : ∀ t, i + t < r → c (i + t) ≠ g0 := by
    intro t
    induction t with
    | zero => exact fun _ => i4
    | succ t ih => exact fun ht => (step (i + t) (by omega) (by omega)).mp (ih (by omega))
  have left : ∀ t, p + t < i → c (i - t) ≠ g0 := by
    intro t
    induction t with
    | zero => exact fun _ => i4
    | succ t ih =>
      intro ht
      refine (step (i - (t + 1)) (by omega) (by omega)).mpr ?_
      rw [show i - (t + 1) + 1 = i - t by omega]
      exact ih (by omega)
  have all : ∀ x, p < x → x < r → c x ≠ g0 := by
    intro x hx1 hx2
    rcases Nat.lt_or_ge x i with hx | hx
    · rw [show x = i - (i - x) by omega]
      exact left (i - x) (by omega)
    · rw [show x = i + (x - i) by omega]
      exact right (x - i) (by omega)
  have b1 := all (p + 1) (by omega) (by omega)
  have b2 := all (r - 1) (by omega) (by omega)
  have b3 : c p = g0 := by omega
  refine ⟨p, r, by omega, hpN, by omega, by omega, by omega, by omega, ?_⟩
  rw [b3]
  exact all

theorem dominant {c : ℕ → ℕ} {N : ℕ} (hv : ∀ x, c x < 3) (h : Free c N)
    (hm : ∀ g < 3, ∃ x, 2 ≤ x ∧ x + 2 < N ∧ c x = g) :
    ∃ R < 3, ∀ x, x + 1 < N → c x ≠ c (x + 1) → c x = R ∨ c (x + 1) = R := by
  by_contra hcon
  push Not at hcon
  have hall : AllChanges c 0 (N - 1) := by
    intro g hg
    obtain ⟨x, h1, h2, h3, h4⟩ := hcon g hg
    exact ⟨x, by omega, by omega, h2, h3, h4⟩
  obtain ⟨p, r, h1, h2, h3, h4, h5, h6, h7⟩ := shortest_window hv hall
  obtain ⟨x, x1, x2, x3⟩ := hm (c p) (hv p)
  by_cases hp : 2 ≤ p
  · exact gap_rainbow hv h (by omega) hp h1 h3 h4 h5 h6 h7
  · have hxr : r ≤ x := by
      by_contra hc
      exact h7 x (by omega) (by omega) x3
    have e1 : N - 1 - (N - 1 - r) = r := by omega
    have e2 : N - 1 - (N - 1 - p) = p := by omega
    have e3 : N - 1 - (N - 1 - r + 1) = r - 1 := by omega
    have e4 : N - 1 - (N - 1 - p - 1) = p + 1 := by omega
    refine gap_rainbow (c := fun x => c (N - 1 - x)) (N := N) (p := N - 1 - r) (r := N - 1 - p)
      (fun x => hv _) h.reflect (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
    · simp only [e1, e2]
      exact h3.symm
    · simp only [e1, e3]
      omega
    · simp only [e1, e4]
      omega
    · simp only [e3, e4]
      omega
    · intro y y1 y2
      simp only [e1]
      rw [← h3]
      exact h7 _ (by omega) (by omega)

/-- The main case of the recessive color: the middle element has the color of the last one. -/
theorem ends_middle {c : ℕ → ℕ} {M m B G R : ℕ} (hv : ∀ x, c x < 3) (h : Free c (M + 2))
    (hB : B < 3) (hG : G < 3) (hR : R < 3) (hBG : B ≠ G) (hBR : B ≠ R) (hGR : G ≠ R)
    (c0 : c 0 = B) (c1 : c 1 = B) (c2 : c 2 = R) (cM : c M = G) (cM1 : c (M + 1) = G)
    (hin : ∀ x, 1 ≤ x → x + 1 ≤ M → c x = R ∨ c (x + 1) = R)
    (hm : 2 * m = M + 1) (cm : c m = G) : False := by
  have hm3 : 3 ≤ m := by
    by_contra hc
    have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with h | h | h <;> rw [h] at cm <;> omega
  have a1 : ∀ k, 1 < k → k < m → c k ≠ G := by
    intro k k1 k2 hk
    have l1 := h 0 k (2 * k) (by omega) (by omega) (by omega)
    have l2 := h 1 k (2 * k - 1) (by omega) (by omega) (by omega)
    have l3 := hin (2 * k - 1) (by omega) (by omega)
    rw [show 2 * k - 1 + 1 = 2 * k by omega] at l3
    omega
  have a2 : ∀ k, m < k → k < M → c k ≠ B := by
    intro k k1 k2 hk
    have l1 := h (2 * k - M) k M (by omega) (by omega) (by omega)
    have l2 := h (2 * k - M - 1) k (M + 1) (by omega) (by omega) (by omega)
    have l3 := hin (2 * k - M - 1) (by omega) (by omega)
    rw [show 2 * k - M - 1 + 1 = 2 * k - M by omega] at l3
    omega
  obtain ⟨x, x1, x2, x3, x4⟩ := last_before (fun y => c y = B) (a := 1) (b := m) (by omega) c1
  have hmidR : ∀ y, x < y → y < m → c y = R := by
    intro y y1 y2
    have l1 := x4 y y1 y2
    have l2 := a1 y (by omega) y2
    have l3 := hv y
    omega
  have hx1 : x ≠ 1 := by
    intro hx
    rcases Nat.mod_two_eq_zero_or_one m with hp | hp
    · have l1 := h 0 (m / 2) m (by omega) (by omega) (by omega)
      have l2 := hmidR (m / 2) (by omega) (by omega)
      omega
    · have l1 := h 1 ((m + 1) / 2) m (by omega) (by omega) (by omega)
      have l2 := hmidR ((m + 1) / 2) (by omega) (by omega)
      omega
  obtain ⟨q, hq⟩ : ∃ q, m = x + q := ⟨m - x, by omega⟩
  have hq1 : q ≠ 1 := by
    intro h1
    have l1 := hin x (by omega) (by omega)
    rw [show x + 1 = m by omega] at l1
    omega
  have hq2 : q % 2 = 1 := by
    by_contra hc
    have l1 := h x ((x + m) / 2) m (by omega) (by omega) (by omega)
    have l2 := hmidR ((x + m) / 2) (by omega) (by omega)
    omega
  have start : ∀ l, 2 ≤ l → l + 1 ≤ 2 * q → l < m → c l = R := by
    intro l l1 l2 l3
    have k1 := hmidR ((2 * m - l + 1) / 2) (by omega) (by omega)
    have k2 := a2 (2 * m - l) (by omega) (by omega)
    have k3 := h l m (2 * m - l) (by omega) (by omega) (by omega)
    have k4 := a1 l (by omega) l3
    have k5 := hv l
    have k6 := hv (2 * m - l)
    rcases Nat.mod_two_eq_zero_or_one l with hp | hp
    · have k7 := h 0 ((2 * m - l + 1) / 2) (2 * m - l) (by omega) (by omega) (by omega)
      omega
    · have k7 := h 1 ((2 * m - l + 1) / 2) (2 * m - l) (by omega) (by omega) (by omega)
      omega
  have spread : ∀ t l, 2 ≤ l → l + 1 ≤ 2 * q → l + 2 * q * t ≤ x → c (l + 2 * q * t) = R := by
    intro t
    induction t with
    | zero =>
      intro l l1 l2 l3
      exact start l l1 l2 (by omega)
    | succ t ih =>
      intro l l1 l2 l3
      rw [Nat.mul_succ] at l3 ⊢
      have k0 := ih l l1 l2 (by omega)
      set w := l + 2 * q * t with hw
      rw [show l + (2 * q * t + 2 * q) = w + 2 * q by omega] at l3 ⊢
      have k1 := h w x (2 * x - w) (by omega) (by omega) (by omega)
      have k2 := a2 (2 * x - w) (by omega) (by omega)
      have k3 := h (w + 2 * q) m (2 * x - w) (by omega) (by omega) (by omega)
      have k4 := a1 (w + 2 * q) (by omega) (by omega)
      have k5 := hv (w + 2 * q)
      have k6 := hv (2 * x - w)
      omega
  have hdiv := Nat.mod_add_div x (2 * q)
  have hlt := Nat.mod_lt x (show 0 < 2 * q by omega)
  set l0 := x % (2 * q)
  set t := x / (2 * q)
  by_cases hl : 2 ≤ l0
  · have := spread t l0 hl (by omega) (by omega)
    rw [hdiv] at this
    omega
  · obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0] at hdiv
        omega
      · exact ⟨t - 1, by omega⟩
    rw [hs, Nat.mul_succ] at hdiv
    have k1 := spread s (l0 + q) (by omega) (by omega) (by omega)
    have k2 := h (l0 + q + 2 * q * s) x m (by omega) (by omega) (by omega)
    omega

theorem ends_false {c : ℕ → ℕ} {M B G R : ℕ} (hv : ∀ x, c x < 3) (h : Free c (M + 2))
    (hB : B < 3) (hG : G < 3) (hR : R < 3) (hBG : B ≠ G) (hBR : B ≠ R) (hGR : G ≠ R)
    (c0 : c 0 = B) (c1 : c 1 = B) (c2 : c 2 = R) (cM : c M = G) (cM1 : c (M + 1) = G)
    (cR : c (M - 1) = R) (hin : ∀ x, 1 ≤ x → x + 1 ≤ M → c x = R ∨ c (x + 1) = R) : False := by
  have hM : 4 ≤ M := by
    by_contra hc
    have : M = 0 ∨ M = 1 ∨ M = 2 ∨ M = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · rw [h1] at cM; omega
    · rw [h1] at cM; omega
    · rw [h1] at cM; omega
    · rw [h1] at cM
      have := h 1 2 3 (by omega) (by omega) (by omega)
      omega
  rcases Nat.mod_two_eq_zero_or_one M with hp | hp
  · have l1 := h 0 (M / 2) M (by omega) (by omega) (by omega)
    have l2 := h 1 (M / 2 + 1) (M + 1) (by omega) (by omega) (by omega)
    have l3 := hin (M / 2) (by omega) (by omega)
    omega
  · have l1 := h 1 ((M + 1) / 2) M (by omega) (by omega) (by omega)
    have l2 := hv ((M + 1) / 2)
    have l3 : c ((M + 1) / 2) = G ∨ c ((M + 1) / 2) = B := by omega
    rcases l3 with l3 | l3
    · exact ends_middle hv h hB hG hR hBG hBR hGR c0 c1 c2 cM cM1 hin (by omega) l3
    · refine ends_middle (c := fun x => c (M + 2 - 1 - x)) (M := M) (m := (M + 1) / 2) (B := G)
        (G := B) (R := R) (fun x => hv _) h.reflect hG hB hR hBG.symm hGR hBR cM1 cM cR ?_ ?_ ?_
        (by omega) ?_
      · rw [show M + 2 - 1 - M = 1 by omega]
        exact c1
      · rw [show M + 2 - 1 - (M + 1) = 0 by omega]
        exact c0
      · intro x h1 h2
        have := hin (M + 2 - 1 - (x + 1)) (by omega) (by omega)
        rw [show M + 2 - 1 - (x + 1) + 1 = M + 2 - 1 - x by omega] at this
        exact this.symm
      · rw [show M + 2 - 1 - (M + 1) / 2 = (M + 1) / 2 by omega]
        exact l3

/-- Besides the dominant color, not both other colors occur at two consecutive positions. -/
theorem no_two_doubles {c : ℕ → ℕ} {N R : ℕ} (hv : ∀ x, c x < 3) (h : Free c N) (hR : R < 3)
    (hdom : ∀ x, x + 1 < N → c x ≠ c (x + 1) → c x = R ∨ c (x + 1) = R) :
    ∀ d i, i + d + 1 < N → c i = c (i + 1) → c (i + d) = c (i + d + 1) → c i ≠ c (i + d) →
      c i ≠ R → c (i + d) ≠ R → False := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hN e1 e2 hne n1 n2
    have hin : ∀ k, 0 < k → k < d → c (i + k) = c (i + k + 1) → c (i + k) = R := by
      intro k k1 k2 k3
      by_contra hc
      by_cases h1 : c (i + k) = c i
      · refine ih (d - k) (by omega) (i + k) (by omega) k3 ?_ ?_ hc ?_ <;>
          rw [show i + k + (d - k) = i + d by omega]
        · exact e2
        · rwa [h1]
        · exact n2
      · exact ih k k2 i (by omega) e1 k3 (Ne.symm h1) n1 hc
    have hd2 : 2 < d := by
      by_contra hc
      have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases this with h1 | h1 | h1
      · rw [h1] at hne
        exact hne rfl
      · rw [h1] at hne
        exact hne e1
      · rw [h1] at hne n2
        have := hdom (i + 1) (by omega)
        rw [show i + 1 + 1 = i + 2 by omega, ← e1] at this
        rcases this hne with h2 | h2
        · exact n1 h2
        · exact n2 h2
    have hin' : ∀ x, 1 ≤ x → x + 1 ≤ d → c (i + x) = R ∨ c (i + (x + 1)) = R := by
      intro x h1 h2
      by_cases h3 : c (i + x) = c (i + x + 1)
      · exact Or.inl (hin x h1 (by omega) h3)
      · exact hdom (i + x) (by omega) h3
    have v1 := hv i
    have v2 := hv (i + d)
    refine ends_false (c := fun x => c (i + x)) (M := d) (B := c i) (G := c (i + d)) (R := R)
      (fun x => hv _) ?_ v1 v2 hR hne n1 n2 rfl e1.symm ?_ rfl e2.symm ?_ hin'
    · intro x y z h1 h2 h3
      exact h (i + x) (i + y) (i + z) (by omega) (by omega) (by omega)
    · have := hin' 1 (by omega) (by omega)
      rcases this with h1 | h1
      · exact absurd (e1.trans h1) n1
      · exact h1
    · have := hin' (d - 1) (by omega) (by omega)
      rw [show d - 1 + 1 = d by omega] at this
      rcases this with h1 | h1
      · exact h1
      · exact absurd h1 n2

/-- A color without consecutive elements is used less often than the dominant color. -/
theorem fewer {c : ℕ → ℕ} {N B G R : ℕ} (hv : ∀ x, c x < 3) (h : Free c N)
    (hBG : B ≠ G) (hBR : B ≠ R) (hGR : G ≠ R)
    (hdom : ∀ x, x + 1 < N → c x ≠ c (x + 1) → c x = R ∨ c (x + 1) = R)
    (hrec : ∀ x, x + 1 < N → c x = G → c (x + 1) ≠ G)
    (exB : ∃ x < N, c x = B) (exG : ∃ x < N, c x = G) :
    ((Finset.range N).filter fun x => c x = G).card <
      ((Finset.range N).filter fun x => c x = R).card := by
  obtain ⟨z, z1, z2, z3, z4⟩ : ∃ z, z < N ∧ c z = R ∧ (∀ k, k + 1 = z → c k ≠ G) ∧
      (z + 1 < N → c (z + 1) ≠ G) := by
    obtain ⟨i, i1, i2⟩ := exB
    obtain ⟨j, j1, j2⟩ := exG
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · obtain ⟨q, q1, q2, q3, q4⟩ := last_before (fun x => c x = B) hij i2
      have w1 := hdom q (by omega)
      have w2 := hv (q + 1)
      have w3 : c (q + 1) ≠ B := by
        rcases Nat.lt_or_ge (q + 1) j with h1 | h1
        · exact q4 (q + 1) (by omega) h1
        · rw [show q + 1 = j by omega]
          omega
      have w4 : c (q + 1) = R := by omega
      refine ⟨q + 1, by omega, w4, ?_, ?_⟩
      · intro k hk
        rw [show k = q by omega]
        omega
      · intro h1
        have := h q (q + 1) (q + 1 + 1) (by omega) (by omega) h1
        omega
    · rw [hij] at i2
      omega
    · obtain ⟨q, q1, q2, q3, q4⟩ := first_after (fun x => c x = B) hij i2
      obtain ⟨u, hu⟩ : ∃ u, q = u + 1 := ⟨q - 1, by omega⟩
      rw [hu] at q3
      have w1 := hdom u (by omega)
      have w2 := hv u
      have w3 : c u ≠ B := by
        rcases Nat.lt_or_ge j u with h1 | h1
        · exact q4 u h1 (by omega)
        · rw [show u = j by omega]
          omega
      have w4 : c u = R := by omega
      refine ⟨u, by omega, w4, ?_, ?_⟩
      · intro k hk
        have := h k u (u + 1) (by omega) (by omega) (by omega)
        omega
      · intro _
        omega
  let f : ℕ → ℕ := fun k => if k < z then k + 1 else k - 1
  have hmem : ∀ k, k < N → c k = G → (k < z ∧ f k = k + 1 ∧ f k < z ∧ c (f k) = R) ∨
      (z < k ∧ f k = k - 1 ∧ z < f k ∧ c (f k) = R) := by
    intro k k1 k2
    rcases Nat.lt_trichotomy k z with hk | hk | hk
    · left
      have e : f k = k + 1 := by
        show (if k < z then k + 1 else k - 1) = k + 1
        simp [hk]
      have w1 : k + 1 ≠ z := fun h1 => z3 k h1 k2
      have w2 := hdom k (by omega)
      have w3 := hrec k (by omega) k2
      rw [e]
      exact ⟨hk, rfl, by omega, by omega⟩
    · rw [hk] at k2
      omega
    · right
      have e : f k = k - 1 := by
        show (if k < z then k + 1 else k - 1) = k - 1
        simp [Nat.not_lt.mpr hk.le]
      obtain ⟨u, hu⟩ : ∃ u, k = u + 1 := ⟨k - 1, by omega⟩
      rw [hu] at k2
      have w1 : u ≠ z := by
        intro h1
        rw [h1] at k2
        exact z4 (by omega) k2
      have w2 := hdom u (by omega)
      have w3 : c u ≠ G := fun h1 => hrec u (by omega) h1 k2
      rw [e, hu, Nat.add_sub_cancel]
      exact ⟨by omega, rfl, by omega, by omega⟩
  have hsub : ((Finset.range N).filter fun x => c x = G).image f ⊆
      ((Finset.range N).filter fun x => c x = R).erase z := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k1, k2⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_range] at k1
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    have := hmem k k1 k2
    omega
  have hinj : Set.InjOn f ((Finset.range N).filter fun x => c x = G) := by
    intro a ha b hb hab
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    obtain ⟨b1, b2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    rw [Finset.mem_range] at a1 b1
    have w1 := hmem a a1 a2
    have w2 := hmem b b1 b2
    omega
  have k1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at k1
  have k2 : z ∈ (Finset.range N).filter fun x => c x = R :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z1, z2⟩
  exact lt_of_le_of_lt k1 (Finset.card_erase_lt_of_mem k2)

theorem large_case {c : ℕ → ℕ} {n : ℕ} (hn : 5 ≤ n) (hv : ∀ x, c x < 3)
    (hc : ∀ b < 3, ((Finset.range (3 * n)).filter fun x => c x = b).card = n) :
    ¬Free c (3 * n) := by
  intro h
  have hm : ∀ g < 3, ∃ x, 2 ≤ x ∧ x + 2 < 3 * n ∧ c x = g := by
    intro g hg
    by_contra hcon
    push Not at hcon
    have hsub : ((Finset.range (3 * n)).filter fun x => c x = g) ⊆
        {0, 1, 3 * n - 2, 3 * n - 1} := by
      intro x hx
      obtain ⟨x1, x2⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_range] at x1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h1
      exact hcon x (by omega) (by omega) x2
    have k1 := Finset.card_le_card hsub
    rw [hc g hg] at k1
    have k2 := k1.trans Finset.card_le_four
    omega
  obtain ⟨R, hR, hdom⟩ := dominant hv h hm
  have ex : ∀ g < 3, ∃ x < 3 * n, c x = g := by
    intro g hg
    obtain ⟨x, x1, x2, x3⟩ := hm g hg
    exact ⟨x, by omega, x3⟩
  have key : ∀ B G, B < 3 → G < 3 → B ≠ G → B ≠ R → G ≠ R →
      ¬∀ x, x + 1 < 3 * n → c x = G → c (x + 1) ≠ G := by
    intro B G hB hG h1 h2 h3 hrec
    have := fewer hv h h1 h2 h3 hdom hrec (ex B hB) (ex G hG)
    rw [hc G hG, hc R hR] at this
    exact lt_irrefl _ this
  have hdouble := no_two_doubles hv h hR hdom
  obtain ⟨B, G, hB, hG, h1, h2, h3⟩ : ∃ B G, B < 3 ∧ G < 3 ∧ B ≠ G ∧ B ≠ R ∧ G ≠ R :=
    ⟨(R + 1) % 3, (R + 2) % 3, by omega, by omega, by omega, by omega, by omega⟩
  have k1 := key B G hB hG h1 h2 h3
  have k2 := key G B hG hB h1.symm h3 h2
  push Not at k1 k2
  obtain ⟨j, j1, j2, j3⟩ := k1
  obtain ⟨i, i1, i2, i3⟩ := k2
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    exact hdouble d i j1 (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [hij] at i2
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
    exact hdouble d j i1 (by omega) (by omega) (by omega) (by omega) (by omega)

/-! Short intervals by a verified search. The list holds the colors of a prefix, last one first. -/

def badNext (l : List ℕ) (a : ℕ) : Bool :=
  (List.range (l.length / 2)).any fun e =>
    Nat.beq (l.getD e 0) a == false && Nat.beq (l.getD (2 * e + 1) 0) a == false &&
      Nat.beq (l.getD e 0) (l.getD (2 * e + 1) 0) == false

def search (n : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => false
  | f + 1, l => (List.range 3).all fun a =>
      Nat.ble n (l.count a) || badNext l a || search n f (a :: l)

def prefixList (c : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => c k :: prefixList c k

theorem prefix_length (c : ℕ → ℕ) (k : ℕ) : (prefixList c k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prefixList, List.length_cons, ih]

theorem prefix_getD (c : ℕ → ℕ) : ∀ k e, e < k → (prefixList c k).getD e 0 = c (k - 1 - e) := by
  intro k
  induction k with
  | zero => intro e he; omega
  | succ k ih =>
    intro e he
    cases e with
    | zero => rfl
    | succ e =>
      rw [prefixList, List.getD_cons_succ, ih e (by omega)]
      congr 1
      omega

theorem prefix_count (c : ℕ → ℕ) (a k : ℕ) :
    (prefixList c k).count a = ((Finset.range k).filter fun x => c x = a).card := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixList, List.count_cons, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : c k = a
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
      simp [h]
    · rw [if_neg h]
      simp [h]

theorem search_spec {c : ℕ → ℕ} {n N : ℕ} (hv : ∀ x, c x < 3) (h : Free c N)
    (hc : ∀ b < 3, ((Finset.range N).filter fun x => c x = b).card = n) :
    ∀ f k, k + f = N → search n f (prefixList c k) = false := by
  intro f
  induction f with
  | zero => intro k _; rfl
  | succ f ih =>
    intro k hk
    by_contra hcon
    rw [Bool.not_eq_false, search, List.all_eq_true] at hcon
    have h1 := hcon (c k) (List.mem_range.mpr (hv k))
    rw [Bool.or_eq_true, Bool.or_eq_true] at h1
    rcases h1 with (h1 | h1) | h1
    · have h2 := Nat.le_of_ble_eq_true h1
      rw [prefix_count] at h2
      have h3 : insert k ((Finset.range k).filter fun x => c x = c k) ⊆
          (Finset.range N).filter fun x => c x = c k := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
        · obtain ⟨x1, x2⟩ := Finset.mem_filter.mp hx
          rw [Finset.mem_range] at x1
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), x2⟩
      have h4 := Finset.card_le_card h3
      rw [Finset.card_insert_of_notMem (by simp), hc (c k) (hv k)] at h4
      omega
    · rw [badNext, List.any_eq_true] at h1
      obtain ⟨e, e1, e2⟩ := h1
      rw [List.mem_range, prefix_length] at e1
      rw [prefix_getD c k e (by omega), prefix_getD c k (2 * e + 1) (by omega)] at e2
      simp only [Bool.and_eq_true, beq_iff_eq] at e2
      obtain ⟨⟨e3, e4⟩, e5⟩ := e2
      have e3 := Nat.ne_of_beq_eq_false e3
      have e4 := Nat.ne_of_beq_eq_false e4
      have e5 := Nat.ne_of_beq_eq_false e5
      have := h (k - 1 - (2 * e + 1)) (k - 1 - e) k (by omega) (by omega) (by omega)
      omega
    · have h2 := ih (k + 1) (by omega)
      rw [prefixList] at h2
      rw [h2] at h1
      exact absurd h1 (by decide)

theorem small_case {c : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hn5 : n < 5) (hv : ∀ x, c x < 3)
    (hc : ∀ b < 3, ((Finset.range (3 * n)).filter fun x => c x = b).card = n) :
    ¬Free c (3 * n) := by
  intro h
  have key := search_spec hv h hc (3 * n) 0 (by omega)
  have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact absurd key (by rw [prefixList]; decide +kernel)
  · exact absurd key (by rw [prefixList]; decide +kernel)
  · exact absurd key (by rw [prefixList]; decide +kernel)
  · exact absurd key (by rw [prefixList]; decide +kernel)

theorem forces_three : RainbowForces 3 3 := by
  refine ⟨by norm_num, ?_⟩
  intro n hn c hc
  by_contra hcon
  have hfree : Free (fun x => (c x).val) (3 * n) := by
    intro x y z hxy hs hz
    by_contra h1
    simp only [not_or] at h1
    obtain ⟨h1, h2, h3⟩ := h1
    apply hcon
    refine ⟨x, y - x, by omega, by omega, ?_⟩
    have e1 : x + 1 * (y - x) = y := by omega
    have e2 : x + 2 * (y - x) = z := by omega
    have e0 : x + 0 * (y - x) = x := by omega
    intro i j hij hj heq
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [e0, e1] at heq
      exact h1 (congrArg Fin.val heq)
    · rw [e0, e2] at heq
      exact h2 (congrArg Fin.val heq)
    · rw [e1, e2] at heq
      exact h3 (congrArg Fin.val heq)
  have hc' : ∀ b < 3, ((Finset.range (3 * n)).filter fun x => (c x).val = b).card = n := by
    intro b hb
    refine Eq.trans (congrArg Finset.card ?_) (hc ⟨b, hb⟩)
    ext x
    simp only [Finset.mem_filter, Fin.ext_iff]
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · exact small_case hn h5 (fun x => (c x).isLt) hc' hfree
  · exact large_case h5 (fun x => (c x).isLt) hc' hfree

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨forces_three, ?_⟩
  rintro u ⟨hu, hforce⟩
  obtain ⟨a, d, hd, hlt, _⟩ := hforce 1 one_pos
    (fun x => if hx : x < u then ⟨x, hx⟩ else ⟨0, hu⟩) (by
      intro b
      rw [Finset.card_eq_one]
      refine ⟨b.val, ?_⟩
      ext x
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.mul_one]
      constructor
      · rintro ⟨h1, h2⟩
        simp only [h1, dite_true] at h2
        exact congrArg Fin.val h2
      · intro h1
        have h2 : x < u := h1 ▸ b.isLt
        refine ⟨h2, ?_⟩
        simp only [h2, dite_true]
        exact Fin.ext h1)
  omega
