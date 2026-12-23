namespace Hello

@[export hello_add]
def add (a b : UInt64) : UInt64 := a + b

@[export hello_greet]
def greet (who : String) : String := "Hello, " ++ who ++ "!"

@[export hello_join]
def join (left right : String) : String := left ++ right

@[export hello_even]
def even (n : UInt32) : Bool := n % 2 == 0

theorem add_zero (n : UInt64) : add n 0 = n := by simp [add]

end Hello
