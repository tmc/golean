package compiler_test

import (
	"context"
	"fmt"
	"log"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

func ExampleDescribe() {
	ctx := context.Background()
	t, err := toolchain.Project(ctx, ".")
	if err != nil {
		log.Fatal(err)
	}
	if err := lake.Check(ctx, t, "."); err != nil {
		log.Fatal(err)
	}
	data, err := compiler.Describe(ctx, t, ".", "Demo")
	if err != nil {
		log.Fatal(err)
	}
	fmt.Println(string(data))
}
